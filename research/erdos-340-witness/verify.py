#!/usr/bin/env python3
"""Build each named module from source in two fresh directories and audit axioms."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = ["Core", "Matching", "SidonMatching", "JointInsertion", "Reflection", "Forest", "Enumeration", "Examples", "BoundaryExample", "Interior", "PackingDual", "History", "PackingBoundary"]
GROUPS = {
    "Sidon340.PackingBoundary": "sidon_A fresh_no_diagonal witnesses_complete triple_pairwise_overlap all_packings_le_one packing_one repair_two_and_no_singleton",
    "Sidon340.PackingDual": "largest_lower_hits_every_overlap packing_cover packing_le_cover exact_packing_duality",
    "Sidon340.History": "reject_iff_not_admissible rejection_update missing_difference_carryover next_admissible_iff greedy_shadow",
    "Sidon340.Interior": "fresh_upper_endpoint_unique fresh_witness_eq_of_upper fresh_three_witnesses_same_vertex fresh_witness_degree_two fresh_insert_iff diagonal_unique ordered_diagonal allWitnesses_nodup mem_allWitnesses covers_iff_hits repair_iff best_cover forced_cover exact_repair_optimum",
    "Sidon340": """isSidon_mono above_delete witness_lt lower_endpoint_unique
upper_endpoint_unique insert_iff_no_witness delete_insert_iff_hits
witnessSupport_iff witness_eq_of_lower witness_eq_of_upper three_witnesses_same_vertex
witness_degree_two witness_cover_iff_admissible
minimum_deletion_eq_witnesses_sub_maximum_matching
minimum_deletion_set_eq_witnesses_sub_maximum_matching
witness_count_le_twice_deletions resistant_of_many_witnesses
insert_pair_iff cross_pair_unique delete_insert_pair_iff one_delete_two_insert_iff
reflected_positive reflected_sidon shifted_collision_reflection_iff
cross_collision_reflection_iff diagonal_collision_reflection_iff
shifted_witnesses_iff_reflected shifted_insert_iff_reflected
cross_iff_reflected_gap diagonal_iff_reflected_omission insert_pair_iff_reflected_patterns
adjacent_iff_overlap adjacent_symm adjacent_lower_is_upper lower_neighbors_unique no_witness_cycle
mem_triplesBelow rejectionWitnesses_nodup mem_rejectionWitnesses canonical_minimum_deletion""",
    "Sidon340.FiniteCover": """length_le_two_of_no_three degree_two_of_no_three
matching_bound empty_matching matching_of_cover cover_of_matching
minimum_cover_eq_vertices_sub_maximum_matching""",
    "Sidon340.Examples": """greedy_prefix_sidon greedy_witnesses14
greedy_single_delete_two_witnesses cross_pair_needed diagonal_needed
joint_repair_cost_two zero_boundary repeated_summands_are_essential
joint_witnesses_complete joint_witness_matching_two""",
    "Sidon340.Boundary": """isSidon_A not_above witnesses_exact witness_list_complete
witness_list_nodup matching_one matching_at_most_one no_single_repair
two_deletions_repair every_repair_needs_two above_hypothesis_is_essential"""
}
NAMES = [ns + "." + short for ns, shorts in GROUPS.items() for short in shorts.split()]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def check(ok, message):
    if not ok:
        raise RuntimeError(message)

def run(args, cwd=ROOT, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(p.stdout, end="", flush=True)
    check(p.returncode == 0, f"exit {p.returncode}: {args}")
    return p.stdout

def main():
    out = ROOT / "artifacts"
    out.mkdir(exist_ok=True)
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    check(lean is not None, "Lean compiler unavailable")
    version = run([lean, "--version"])
    check("version 4.36.0," in version, f"wrong toolchain: {version}")
    head = run(["git", "rev-parse", "HEAD"]).strip()
    sources = {m: (ROOT / (m + ".lean")).read_text() for m in MODULES}
    for module, text in sources.items():
        code = re.sub(r"/-.*?-/", "", text, flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        check(not re.search(r"\b(sorry|admit|sorryAx|native_decide|unsafe|run_tac)\b|^\s*(axiom|constant)\s", code, re.M),
              f"proof escape in {module}")
    audit = "\n".join("import " + m for m in MODULES) + "\n\n"
    audit += "\n".join("#print axioms " + name for name in NAMES) + "\n"
    all_axioms = None
    for attempt in (1, 2):
        with tempfile.TemporaryDirectory(prefix="erdos340-replay-") as temp:
            directory = Path(temp)
            for module, text in sources.items():
                (directory / (module + ".lean")).write_text(text)
            (directory / "Audit.lean").write_text(audit)
            env = dict(os.environ, LEAN_PATH=str(directory),
                       ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0")
            log = ""
            for module in MODULES:
                print(f"Replay {attempt}: compiling {module}", flush=True)
                log += run([lean, "-j1", "-DwarningAsError=true", "-o",
                            module + ".olean", module + ".lean"], cwd=directory, env=env)
            axlog = run([lean, "-j1", "-DwarningAsError=true", "Audit.lean"],
                        cwd=directory, env=env)
            found = {}
            pattern = r"'([^']+)' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
            for name, _, content in re.findall(pattern, axlog):
                check(name not in found, f"duplicate axiom report: {name}")
                axs = {a.strip() for a in content.split(",") if a.strip()}
                check(axs <= ALLOWED, f"disallowed axioms: {name}: {axs}")
                found[name] = sorted(axs)
            check(set(found) == set(NAMES), f"axiom report mismatch: {set(NAMES)^set(found)}")
            if all_axioms is not None:
                check(found == all_axioms, "replays disagree")
            all_axioms = found
            (out / f"replay-{attempt}.log").write_text(log + axlog)
    tests = run([sys.executable, "replay.py"])
    optimized = run([sys.executable, "-O", "replay.py"])
    check(tests == optimized, "Python optimized replay disagrees")
    (out / "tests.json").write_text(tests)
    manifest = {
        "commit": head, "lean": version.strip(), "fresh_source_replays": 2,
        "axioms": all_axioms,
        "source_sha256": {m + ".lean": hashlib.sha256(t.encode()).hexdigest()
                          for m, t in sources.items()},
        "test_results": json.loads(tests)
    }
    (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"PASS: {len(NAMES)} named axiom audits; two fresh builds; arithmetic replays normal and -O")

if __name__ == "__main__":
    main()

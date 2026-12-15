"""Compile four exact sources in a fresh directory and audit named axioms.

Usage: python3 verify.py /path/to/mathlib4
The Mathlib checkout and compiler must match the immutable pins below.
"""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile

MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "4.33.1"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
AUDITS = {
    "TenCore.lean": [
        "Erdos650Ten.unique_deficiency",
        "Erdos650Ten.saturated_impossible",
        "Erdos650Ten.closure_falsifier",
        "Erdos650Ten.pooled_count_falsifier",
        "Erdos650Ten.capacity_boundary",
    ],
    "Ten.lean": [
        "Erdos650.integer_matching",
        "Erdos650.matching_of_card_le_ten",
        "Erdos650.fScale_three_eq_of_le_ten",
        "Erdos650.fScale_three_ten",
    ],
    "Target.lean": [
        "Erdos650Three.good_iff_scale",
        "Erdos650Three.f3_eq_fScale",
        "Erdos650Three.f3_eq_self_of_le_ten",
        "Erdos650Three.f3_ten",
        "Erdos650Three.strict_endpoint_control",
    ],
    "Inventory.lean": [
        "Erdos650Inventory.inventory_real",
        "Erdos650Inventory.inventory_nat",
        "Erdos650Inventory.integer_neighborhood_bound",
        "Erdos650Inventory.mem_realNeighbors",
        "Erdos650Inventory.real_neighborhood_bound",
        "Erdos650Inventory.deficiency_payment",
        "Erdos650Inventory.partial_hall",
        "Erdos650Inventory.matching_of_square_large",
        "Erdos650Inventory.good_mono",
        "Erdos650Inventory.matching_of_square",
        "Erdos650Inventory.good_upper",
        "Erdos650Inventory.f3_upper",
        "Erdos650Inventory.rank_le_f3",
        "Erdos650Inventory.f3_square_lower",
        "Erdos650Inventory.balanced_inventory",
        "Erdos650Inventory.small_square_falsifier",
        "Erdos650Inventory.endpoint_loss_falsifier"
    ],
}


def run(command, cwd, env=None):
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout, end="")
        raise SystemExit(result.returncode)
    return result.stdout


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    mathlib = Path(sys.argv[1]).resolve()
    source = Path(__file__).resolve().parent
    if run(["git", "rev-parse", "HEAD"], mathlib).strip() != MATHLIB:
        raise SystemExit("Wrong Mathlib commit")
    version = run(["lake", "env", "lean", "--version"], mathlib)
    if not re.search(r"version " + re.escape(LEAN) + r"(?:,|\))", version):
        raise SystemExit("Wrong compiler: " + version)
    print(version, end="")
    print("Mathlib", MATHLIB)
    print("Source commit", run(["git", "rev-parse", "HEAD"], source).strip())
    lean = run(["lake", "env", "which", "lean"], mathlib).strip()
    paths = run(["lake", "env", "printenv", "LEAN_PATH"], mathlib).strip().split(os.pathsep)
    paths = [str(Path(p) if Path(p).is_absolute() else mathlib / p) for p in paths]
    with tempfile.TemporaryDirectory(prefix="erdos650-ten-") as directory:
        fresh = Path(directory)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([str(fresh), *paths])
        for filename, names in AUDITS.items():
            data = (source / filename).read_bytes()
            text = data.decode("utf-8")
            if re.search(r"\b(?:sorry|admit|native_decide|axiom|unsafe)\b", text):
                raise SystemExit("Forbidden proof escape in " + filename)
            (fresh / filename).write_bytes(data)
            print("SHA256", filename, hashlib.sha256(data).hexdigest())
            output = run([lean, "-DwarningAsError=true", "-o",
                          str(fresh / filename.replace(".lean", ".olean")), filename],
                         fresh, env)
            print(output, end="")
            for name in names:
                pattern = (r"'" + re.escape(name) +
                           r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
                found = re.findall(pattern, output)
                if len(found) != 1:
                    raise SystemExit("Missing or repeated axiom report: " + name)
                axioms = set(filter(None, map(str.strip, found[0].split(","))))
                if not axioms <= STANDARD:
                    raise SystemExit("Unapproved axioms for " + name + ": " + repr(axioms))
        print("PASS:", len(AUDITS), "sources compiled;", sum(map(len, AUDITS.values())),
              "exact named axiom reports are standard-only")


if __name__ == "__main__":
    main()

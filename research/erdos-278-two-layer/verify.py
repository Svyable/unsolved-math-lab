#!/usr/bin/env python3
"""Fresh-source core and cost replay, with named transitive axiom audits."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
DECLARATIONS = (
    "matching_identity", "extend_pair_count", "all_triples_count",
    "binary_triple_identity", "weighted_pair_cost_lower",
    "matching_cost_exact_minimum", "matching_polynomial_exact_maximum",
    "two_columns_cost_falsifier", "reversed_sign_falsifier",
)
EXPECTED = {"Erdos278TwoLayer." + name for name in DECLARATIONS}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def run(command, directory=None, environment=None):
    result = subprocess.run(command, cwd=directory, env=environment,
                            text=True, capture_output=True)
    print(result.stdout, end="")
    print(result.stderr, end="")
    require(result.returncode == 0, "Command failed: " + " ".join(command))
    return result.stdout

def main():
    sources = {name: (HERE / (name + ".lean")).read_text()
               for name in ("TwoLayer", "Cost")}
    for name, source in sources.items():
        require(not re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\b",
                              source, re.MULTILINE),
                "Forbidden proof placeholder or axiom in " + name)
    lean = os.environ.get("LEAN", "lean")
    version = run([lean, "--version"])
    require("version 4.36.0," in version, "Use the pinned Lean 4.36.0 toolchain")
    with tempfile.TemporaryDirectory(prefix="erdos278-audit-") as directory:
        path = Path(directory)
        environment = os.environ.copy()
        inherited = environment.get("LEAN_PATH", "")
        environment["LEAN_PATH"] = directory + (os.pathsep + inherited if inherited else "")
        for name, source in sources.items():
            (path / (name + ".lean")).write_text(source)
            run([lean, "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"],
                directory, environment)
        (path / "Audit.lean").write_text("import Cost\n" + "\n".join(
            "#print axioms Erdos278TwoLayer." + name for name in DECLARATIONS
        ) + "\n")
        output = run([lean, "-DwarningAsError=true", "Audit.lean"], directory, environment)
    reports = {}
    for name, axioms in re.findall(
            r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
        require(name not in reports, "Duplicate axiom audit")
        reports[name] = {item.strip() for item in axioms.split(",") if item.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        require(name not in reports, "Duplicate axiom audit")
        reports[name] = set()
    require(set(reports) == EXPECTED, "Missing or unexpected named axiom audits")
    require(all(axioms <= ALLOWED for axioms in reports.values()),
            "Nonstandard axiom found")
    print(f"PASS: {len(EXPECTED)} named transitive axiom audits; standard axioms only")

if __name__ == "__main__":
    main()

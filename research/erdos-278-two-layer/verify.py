#!/usr/bin/env python3
"""Replay the actual-coloring theorem and inspect all transitive proof axioms."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "TwoLayer.lean"
EXPECTED = {
    "Erdos278TwoLayer.matching_identity",
    "Erdos278TwoLayer.extend_pair_count",
    "Erdos278TwoLayer.all_triples_count",
    "Erdos278TwoLayer.binary_triple_identity",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def main():
    source = SOURCE.read_text()
    require(not re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\b",
                          source, re.MULTILINE), "Forbidden proof placeholder or axiom")
    audit = source + "\n" + "\n".join(
        "#print axioms Erdos278TwoLayer." + name
        for name in ("extend_pair_count", "all_triples_count", "binary_triple_identity")
    ) + "\n"
    lean = os.environ.get("LEAN", "lean")
    version = subprocess.run([lean, "--version"], check=True, text=True,
                             capture_output=True).stdout.strip()
    require("version 4.36.0," in version, "Use the pinned Lean 4.36.0 toolchain")
    print(version)
    with tempfile.TemporaryDirectory(prefix="erdos278-audit-") as directory:
        path = Path(directory) / "TwoLayerAudit.lean"
        path.write_text(audit)
        result = subprocess.run([lean, "-DwarningAsError=true", str(path)],
                                text=True, capture_output=True)
    print(result.stdout, end="")
    print(result.stderr, end="")
    require(result.returncode == 0, "Lean compilation failed")
    reports = {}
    for name, axioms in re.findall(
            r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout):
        require(name not in reports, "Duplicate axiom audit")
        reports[name] = {item.strip() for item in axioms.split(",") if item.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", result.stdout):
        require(name not in reports, "Duplicate axiom audit")
        reports[name] = set()
    require(set(reports) == EXPECTED, "Missing or unexpected named axiom audits")
    require(all(axioms <= ALLOWED for axioms in reports.values()),
            "Nonstandard axiom found")
    print("PASS: four named transitive axiom audits; standard axioms only")

if __name__ == "__main__":
    main()

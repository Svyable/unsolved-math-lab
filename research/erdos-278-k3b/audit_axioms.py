#!/usr/bin/env python3
"""Check the nine named declaration reports from the Lean compiler."""
from pathlib import Path
import re
import sys

expected = [
    "matching_identity", "monoPairs_lower", "weighted_pair_defect",
    "uniformNumerator_le", "monoPairs_row_split", "monoTriples_row_split",
    "uniformNumerator_row_split", "two_column_falsifier", "three_color_falsifier",
]
allowed = {"propext", "Classical.choice", "Quot.sound"}
source = Path("K3bMatching.lean").read_text()
if re.search(r"\b(sorry|admit|native_decide)\b", source):
    raise SystemExit("unapproved proof placeholder or evaluation tactic")
imports = re.findall(r"^import\s+(.+)$", source, re.MULTILINE)
if imports != ["Lean"]:
    raise SystemExit(f"unexpected import surface: {imports!r}")
log = Path(sys.argv[1] if len(sys.argv) > 1 else "audit.log").read_text()
for short in expected:
    name = "Erdos278K3b." + short
    pattern = rf"'{re.escape(name)}' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    found = list(re.finditer(pattern, log))
    if len(found) != 1:
        raise SystemExit(f"{name}: expected one axiom report, found {len(found)}")
    dependencies = {x.strip() for x in (found[0].group(1) or "").split(",") if x.strip()}
    if not dependencies <= allowed:
        raise SystemExit(f"{name}: unapproved dependencies {sorted(dependencies - allowed)}")
    print(f"{name}: {', '.join(sorted(dependencies)) or 'no axioms'}")
print(f"PASS: {len(expected)} named declarations, standard axioms only")

"""Require the named exact-head audits and only the three standard axioms."""
from pathlib import Path
import re
import sys

expected = {
    "Erdos677.gcd_lcm",
    "Erdos677.product_eq_lcm_mul_correction",
    "Erdos677.correction_period",
    "Erdos677.correction_seven_period",
    "Erdos677.correction_seven_mod",
    "Erdos677.seven_residue_cut",
    "Erdos677.seven_aligned_cut",
}
text = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
    if name in expected:
        actual = {x.strip() for x in deps.split(",") if x.strip()}
        if not actual <= allowed:
            raise SystemExit(f"Unaccepted axioms for {name}: {actual - allowed}")
        seen.add(name)
for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
    if name in expected:
        seen.add(name)
if seen != expected:
    raise SystemExit(f"Missing named audits: {sorted(expected - seen)}")
for name in ["BlockLcm.lean", "SevenDefect.lean"]:
    source = (Path("research/erdos-677") / name).read_text()
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\b", source, re.M):
        raise SystemExit(f"Unaccepted proof token in {name}")
print(f"PASS: {len(seen)} named declarations, standard axioms only")

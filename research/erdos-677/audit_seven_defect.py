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
    "Erdos677.seven_correction_table",
    "Erdos677.seven_correction_lookup",
    "Erdos677.seven_ratio_pair_valid",
    "Erdos677.seven_ratio_distinct",
    "Erdos677.seven_finite_ratio_cover",
    "Erdos677.seven_finite_ratio_realized",
    "Erdos677.seven_residue_cut_count",
    "Erdos677.seven_residue_survivor_count",
    "Erdos677.seven_collision_ratio",
    "Erdos677.seven_disjoint_collision_ratio",
    "Erdos677.seven_overlap_falsifier",
    "Erdos677.seven_short_period_falsifier",
    "Erdos677.blockProduct_mod_congr",
    "Erdos677.seven_ratio_gap_mod",
    "Erdos677.seven_gap_17_19_certificate",
    "Erdos677.seven_gap_eight_certificate",
    "Erdos677.seven_gap_root_obstruction",
    "Erdos677.seven_gap_prime_cut",
    "Erdos677.seven_gap_mod323_cut",
    "Erdos677.seven_two_start_mod323_cut",
    "Erdos677.seven_gap_three_prime_cut",
    "Erdos677.seven_gap_mod7429_cut",
    "Erdos677.seven_gap_eight_cut",
    "Erdos677.seven_gap_overlap_control",
    "Erdos677.seven_collision_ratio_with_correction",
    "Erdos677.seven_carry_ratio_certificate",
    "Erdos677.seven_gap_carry17_certificate",
    "Erdos677.seven_collision_carry_ratios",
    "Erdos677.seven_gap_carry17_cut",
    "Erdos677.seven_gap_mod68_cut",
    "Erdos677.seven_modular_pass_control",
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
for name in ["BlockLcm.lean", "SevenDefect.lean", "SevenResidueCertificate.lean", "SevenGapObstruction.lean"]:
    source = (Path("research/erdos-677") / name).read_text()
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\b", source, re.M):
        raise SystemExit(f"Unaccepted proof token in {name}")
print(f"PASS: {len(seen)} named declarations, standard axioms only")

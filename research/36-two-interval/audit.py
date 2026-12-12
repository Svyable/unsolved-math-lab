#!/usr/bin/env python3
"""Audit named kernel declarations, not merely a successful process exit."""
from pathlib import Path
import re
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {
"Erdos36.TwoIntervals": [
"six_witness_lower","six_witness_stability","six_witness_equality",
"construction_upper","centered_upper","optimal_construction",
"witness_bx","witness_by","witness_bz","witness_combined","witness_a","witness_neg_a",
"correlation_reflection","all_correlation_lower",
"aPoints_nodup","bPoints_nodup","aPoints_length","bPoints_length","complementary_runs",
"bInside_iff","discreteCorrelation_eq","exact_two_interval_peak","discrete_lower_witness"],
"Erdos36.IntervalCounting": [
"hits_eq_intersectionLength","mem_points","points_nodup","countP_three_intervals"]}
names = {ns+"."+name for ns, decls in expected.items() for name in decls}
log = Path("audit.log").read_text()
found = {}
for name, deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log):
    axioms = {x.strip() for x in deps.split(",") if x.strip()}
    assert axioms <= allowed, (name,axioms)
    found[name] = sorted(axioms)
for name in re.findall(r"'([^']+)' does not depend on any axioms",log):
    found[name] = []
assert names == set(found), (names-set(found),set(found)-names,log)
for path in Path(".").glob("*.lean"):
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",path.read_text()),path
print("PASS: all",len(names),"named declarations; standard axioms only")

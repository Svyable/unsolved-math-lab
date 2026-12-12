"""Reject missing declarations and nonstandard transitive axioms."""
import re
import sys
from pathlib import Path

expected = {
    'Erdos650BalancedSingles.' + name for name in (
        'exact_row', 'row_geometry', 'balanced_five_five', 'four_four_four',
        'exact_neighborhood', 'exceeds_nine', 'candidates_exact',
        'no_additional_stride', 'period_strides', 'translated_exact_row',
        'positive_matching')
} | {
    'Erdos650MultiCorner.' + name for name in (
        'avoidsGap_neg', 'crossing_injective_avoids_gap',
        'reflected_pair_forces_overlap', 'three_corners',
        'three_points_force_half_gap', 'three_middle_outer_bounds',
        'three_middle_impossible')
}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
text = '\n'.join(Path(p).read_text() for p in sys.argv[1:])
reports = re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
    text, re.M)
if len(reports) != len(expected) or {name for name, _ in reports} != expected:
    raise RuntimeError(('missing or unexpected reports', reports))
for name, axioms in reports:
    if set(filter(None, (s.strip() for s in axioms.split(',')))) - allowed:
        raise RuntimeError(('nonstandard axioms', name, axioms))
print('PASS', len(expected), 'exact named standard-only axiom reports')

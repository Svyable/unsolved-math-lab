#!/usr/bin/env python3
"""Finite controls for the sharp four-by-four midpoint theorem.
This replay is independent arithmetic evidence, not a substitute for Lean.
All checks stay active under python -O.
"""
from collections import Counter
from itertools import product

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def admissible(left, right, midpoints):
    return [(u, (u+z)//2, z) for u, z in product(left, right)
            if (u+z) % 2 == 0 and (u+z)//2 in midpoints]

left, right, midpoints = {0,2,4,10}, {20,22,28,30}, {11,12,15,16}
rows = admissible(left, right, midpoints)
gaps = [z-u for u, _, z in rows]
require(len(rows) == 10, "sharp witness does not have ten rows")
require(len(set(gaps)) == 10, "sharp witness repeats a gap")
require(sorted(gaps) == [10,12,16,18,20,22,24,26,28,30], "wrong witness gaps")
require(all(u < z for u, z in product(left, right)), "outer ordering")
middle_sizes = Counter(v for _, v, _ in rows)
difference_sizes = Counter(z-u for u, z in product(left, right))
middle_collisions = sum(n*(n-1) for n in middle_sizes.values())
difference_collisions = sum(n*(n-1) for n in difference_sizes.values())
require(middle_collisions == difference_collisions == 16, "wrong collision equality")
require(sorted(middle_sizes.values()) == [2,2,3,3], "wrong midpoint multiplicities")

# The same sharp geometry fits the actual thirds; this is not divisor closure.
left_shifted = {u+12 for u in left}
right_shifted = {z+24 for z in right}
mid_shifted = {v+18 for v in midpoints}
shifted = admissible(left_shifted, right_shifted, mid_shifted)
k, N = 1, 21
require(len(shifted) == 10, "shifted witness changed support size")
require(all(k < u <= k+N for u in left_shifted), "left third")
require(all(k+N < v <= k+2*N for v in mid_shifted), "middle third")
require(all(k+2*N < z < k+3*N for z in right_shifted), "right third")
require(len({z-u for u, _, z in shifted}) == 10, "shifted gaps repeat")
require(any(u % ((z-u)//2) != 0 for u, _, z in shifted),
        "control must retain a missing actual-divisor bridge")

# Delete distinct gaps: twelve actual midpoint-admissible cells survive.
bad = admissible({0,2,4,6}, {20,22,24,26}, {12,13,14,15})
require(len(bad) == 12, "threshold-deletion control lost its twelve cells")
require(len({z-u for u, _, z in bad}) < 12, "negative control has distinct gaps")

# Exhaust all occupancy histograms for sixteen cells, at least eleven
# occupied fibers, and fiber size at most four. This is a finite check of
# the new upper budget; the Lean proof derives it from the actual fibers.
histograms = []
for n1, n2, n3, n4 in product(range(17), range(9), range(6), range(5)):
    if n1 + 2*n2 + 3*n3 + 4*n4 != 16:
        continue
    occupied = n1+n2+n3+n4
    if occupied < 11:
        continue
    collisions = 2*n2+6*n3+12*n4
    require(collisions <= 18, ("occupancy counterexample", n1,n2,n3,n4))
    require(occupied+3*n4 <= 16, "full-fiber budget")
    require(collisions+16+3*occupied <= 64+3*n4, "collision budget")
    histograms.append((n1,n2,n3,n4,collisions))
require(histograms, "empty histogram replay")
require(max(h[-1] for h in histograms) == 18, "wrong sharp occupancy cap")
require((9,0,1,1,18) in histograms, "missing cap-equality histogram")

# Eleven selected rows on at most four midpoint marks force >=20
# ordered midpoint collisions; the same grid's upper cap is eighteen.
require(4*11-6*4 == 20 and 20 > 18, "failed contradiction arithmetic")
print("PASS sharp witness: 10 rows, 10 distinct gaps, collision counts 16=16")
print("PASS strict-third embedding; actual divisor closure remains absent")
print("PASS gap-injectivity deletion: 12 rows, repeated gaps")
print(f"PASS {len(histograms)} occupancy histograms; exact upper budget 18")
print("SHARP_FOUR_ARITHMETIC_EXIT=0")

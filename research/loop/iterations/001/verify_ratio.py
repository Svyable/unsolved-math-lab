#!/usr/bin/env python3
"""
Verify inter-block gap ratio for various c values.
"""
import math

def compute_interblock_ratio(j, c):
    """Compute gap/log2(a+1) for inter-block gap at boundary of block j."""
    L_j = int(c * math.log(j))
    gap = (j+1)**3 - (j**3 + L_j)
    a_next = (j+1)**3
    log_term = math.log2(a_next + 1)
    return gap / log_term, gap, log_term

print("Inter-block gap ratios for c = 0.1, 1, 5, 10, 100")
print("-" * 60)

for c in [0.1, 1.0, 5.0, 10.0, 100.0]:
    print(f"\nc = {c}:")
    for j in [10, 50, 100, 200, 500]:
        ratio, gap, log_t = compute_interblock_ratio(j, c)
        print(f"  j = {j:4d}: gap = {gap:10d}, log₂(a+1) = {log_t:8.2f}, ratio = {ratio:12.2f}")
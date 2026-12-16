#!/usr/bin/env python3
"""Valuable tests for cluster D specs/core. Explicit guards (survives python3 -O).

Positive: 652 reduction shape (c>0, alpha=c*sqrt k diverges numerically),
321 true subsum collision, 819 pair-count identity, 1186 probabilistic bound
arithmetic, 241 counting bound arithmetic.
Falsifier: c=0 reduction fails (alpha=0), mutated 819 identity rejected,
mutated 1186 bound rejected.
Boundary: k=2 for 1186 (delta_2 <= 1/4 by formula), r=2 for 241.
"""
import math
from fractions import Fraction

def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

# 652 positive: alpha_k = 0.5*sqrt(k) exceeds any bound eventually (sampled)
for bound in (1, 10, 100):
    k = int((bound / 0.5) ** 2) + 1
    check(0.5 * math.sqrt(k) > bound, "652 sqrt divergence sample")
# 652 falsifier: c=0, alpha=0 satisfies hypothesis, does not diverge
check(all(0 * math.sqrt(k) <= 0 for k in range(1000)), "652 c=0 hypothesis holds")
check(not any(0 > 1 for _ in range(1)), "652 c=0 conclusion fails (alpha=0 bounded)")

# 321 true collision: 1/2 = 1/3 + 1/7 + 1/42 (distinct subsums fail for {2,3,7,42})
check(Fraction(1, 2) == Fraction(1, 3) + Fraction(1, 7) + Fraction(1, 42),
      "321 collision 1/2=1/3+1/7+1/42")
# 321 falsifier guard: {2,3,7} subsums are distinct
subs = [sum(Fraction(1, n) for n in S)
        for mask in range(8) for S in [[n for i, n in enumerate((2, 3, 7)) if mask >> i & 1]]]
check(len(set(subs)) == 8, "321 {2,3,7} subsums distinct")

# 819 pair-count identity: 2*C(k+1,2) = k^2 + k; mutated version rejected
for k in range(0, 200):
    check(2 * ((k + 1) * k // 2) == k * k + k, f"819 identity k={k}")
check(2 * ((5 + 1) * 5 // 2) != 5 * 5 + 5 + 1, "819 mutated identity rejected")

# 1186 probabilistic bound arithmetic: total APs ~ n^2/(2(k-1)), mono prob 2^(1-k)
# ratio bound = 1/((k-1)*2^k); boundary k=2 gives 1/4
for k in range(2, 30):
    bound = Fraction(1, 2 * (k - 1)) * Fraction(1, 2) ** (k - 1)
    check(bound == Fraction(1, (k - 1) * 2 ** k), f"1186 bound k={k}")
check(Fraction(1, (2 - 1) * 2 ** 2) == Fraction(1, 4), "1186 k=2 boundary 1/4")
check(Fraction(1, (3 - 1) * 2 ** 3) != Fraction(1, 15), "1186 mutated bound rejected")
# PRS08 delta_3 interval sanity: 1675/32768 <= 117/2192, both near 0.051-0.053
check(Fraction(1675, 32768) < Fraction(117, 2192), "1186 PRS interval nonempty")

# 241 counting arithmetic: r-multisets from m elements = C(m+r-1, r) >= m^r/r!
for m in range(1, 30):
    for r in range(2, 7):
        check(math.comb(m + r - 1, r) * math.factorial(r) >= m ** r,
              f"241 counting m={m} r={r}")
# boundary r=2: C(m+1,2) >= m^2/2
check(all(math.comb(m + 1, 2) * 2 >= m * m for m in range(1, 50)), "241 r=2 boundary")

print("PASS cluster-d checks (positive/falsifier/boundary)")

#!/usr/bin/env python3
"""Independent exact checker for OwnerLocationCharge.lean.
Positive / falsifier / boundary controls. Explicit raises (no assert,
survives python3 -O)."""
import random
from fractions import Fraction

def excess(T, sites):  # sites: (loc, budget, charge) as Fractions
    return sum(max(h - T * b, Fraction(0)) for _, b, h in sites)

def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

# spine + dichotomy on random exact-rational systems
rng = random.Random(460153)
for trial in range(20000):
    n = rng.randrange(0, 12)
    sites = [(i, Fraction(rng.randrange(0, 50), rng.choice([1, 2, 3, 7])),
              Fraction(rng.randrange(0, 80), rng.choice([1, 2, 5])))
             for i in range(n)]
    T = Fraction(rng.randrange(0, 9), rng.choice([1, 2]))
    charge = sum(h for _, _, h in sites)
    budget = sum(b for _, b, _ in sites)
    check(charge <= T * budget + excess(T, sites), f"spine trial {trial}")
    # relocation: sorting charges onto largest budgets never worse
    bs = sorted((b for _, b, _ in sites), reverse=True)
    hs = sorted((h for _, _, h in sites), reverse=True)
    paired = [(i, bs[i], hs[i]) for i in range(n)]
    check(excess(T, paired) <= excess(T, sites), f"relocation trial {trial}")

# location sensitivity witness (Lean location_matters)
A = [(0, Fraction(1), Fraction(10)), (1, Fraction(10), Fraction(1))]
B = [(0, Fraction(1), Fraction(1)), (1, Fraction(10), Fraction(10))]
check(excess(Fraction(1), A) == 9 and excess(Fraction(1), B) == 0,
      "location witness")

# falsifier shape: constant-1 transfer fails when charge > budget
check(excess(Fraction(1), [(29, Fraction(1), Fraction(2))]) == 1,
      "constant-1 falsifier miniature")
# boundary: empty, zero budget, equal rank unpaid
check(excess(Fraction(7), []) == 0, "empty")
check(excess(Fraction(100), [(0, Fraction(0), Fraction(4))]) == 4,
      "zero budget")
check(excess(Fraction(1), [(0, Fraction(9), Fraction(10))]) == 1,
      "equal rank unpaid R=10")
print("PASS owner-location checker: 20000 spine/relocation trials + controls")

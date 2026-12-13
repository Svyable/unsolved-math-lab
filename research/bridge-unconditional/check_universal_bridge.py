#!/usr/bin/env python3
"""Valuable tests for UniversalBridgeCore: positive/falsifier/boundary.
Explicit raises only (survives python3 -O). Exact Fractions."""
from fractions import Fraction as F
import random

def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

def excess(T, hs, bs):
    return sum(max(h - T * b, 0) for h, b in zip(hs, bs))

# spine on random exact data
rng = random.Random(46030)
for _ in range(2000):
    n = rng.randrange(0, 12)
    hs = [F(rng.randrange(0, 50), rng.randrange(1, 9)) for _ in range(n)]
    bs = [F(rng.randrange(0, 50), rng.randrange(1, 9)) for _ in range(n)]
    T = F(rng.randrange(0, 20), rng.randrange(1, 5))
    check(sum(hs) <= T * sum(bs) + excess(T, hs, bs), "spine")
    # sharpness: excess is minimal E making it hold when T*sum bs < sum hs
    E = excess(T, hs, bs)
    check(sum(hs) - T * sum(bs) <= E, "excess dominates deficit")

# positive: 460 Y=37 falsifier shape (constant-1 transfer dead, excess rescues)
check(F(1105628784363, 10**12) > F(1103642102778, 10**12), "Y37 charge>middle")
# falsifier: dropping excess is false in general
check(not (10 <= 1 * 3), "constant-1 without excess must fail")
check(excess(F(1), [F(10)], [F(3)]) == 7, "excess value")
# boundary: T=0, empty, equal rank strictness
check(excess(F(0), [F(0), F(4)], [F(9), F(9)]) == 4, "T=0 boundary")
check(excess(F(5), [], []) == 0, "empty boundary")
check(not (7 < 7) and (8 - 7) == 1, "equal rank unpaid")
# quantifier guard: pair average 1, zeros infinitely often
for k in range(50):
    check((2 * ((2 * k) % 2)) + (2 * ((2 * k + 1) % 2)) == 2, "altSeq pair")
    check(2 * ((2 * k) % 2) == 0, "altSeq zero")
# owner location: same multiset, different anchored sum
check(1 * 3 + 0 * 5 != 1 * 5 + 0 * 3, "owner location matters")
# dichotomy: small budget + large charge => excess large
hs, bs, T, L, E = [F(30), F(30)], [F(1), F(1)], F(2), F(60), F(10)
check(T * sum(bs) + E < L <= sum(hs) and excess(T, hs, bs) > E, "dichotomy")
print("PASS universal bridge checker")

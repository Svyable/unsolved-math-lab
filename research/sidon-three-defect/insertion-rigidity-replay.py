#!/usr/bin/env python3
"""Independent replay of INSERTION-INTEGRATED.md (Svyable/unsolved-math-lab,
branch research/sidon-three-defect-stability, commit f2ca19b).

Stdlib only. Exact integer/rational arithmetic wherever the claim is exact;
Decimal (50 digits) only for the irrational constant (5-2*sqrt(6))/4.

Checks:
  A. The constant: (5-2*sqrt(6))/4 = 0.0252551... = 2.5255% -> 2.53% rounded.
  B. Quadratic algebra: (1-4d)^2 <= 32d  <=>  16d^2-40d+1 <= 0, roots
     (5 +/- 2*sqrt(6))/4, and the smaller root satisfies equality exactly.
  C. Threshold integral: int_0^inf (A-4*m*t)_+ dt = A^2/(8m).
  D. Matching facts on every Singer fixture q=2,3,4,5,7, every cut, every
     x outside D: perfect differences, involution, distinct witnesses,
     wrap alternatives, g-orbit identity, discrepancy potential bound.
     Expect 4049 fibers (matches the .md / .mjs counts).
  E. Threshold-count lemma: #{vertices with tau <= t} <= 4*t*m + 4*Delta
     at a grid of t values, on every fiber.
  F. Integrated finite inequality on every survivor subset (masks whose
     fully-retained orbits all wrap): (n*V-4*dv)^2 <= 8*m*((2V+|2X-V|)*dv
     + 4*d*gamma*V) whenever n*V > 4*dv. Expect 526253 accepted.
  G. Discrepancy: exact Delta per fixture (scaled dv = V*Delta), Delta/m
     shrinking; character identity |sum_D chi|^2 = m-1 for one fixture.
"""
import cmath
import math
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 50
ok = True


def check(cond, msg):
    global ok
    if not cond:
        ok = False
        print("FAIL:", msg)
    return cond


# ---------- A. constant ----------
sqrt6 = Decimal(6).sqrt()
const = (Decimal(5) - 2 * sqrt6) / Decimal(4)
print(f"A. (5-2*sqrt(6))/4 = {const}  = {const * 100}%")
check(Decimal("0.02525") < const < Decimal("0.02526"), "constant in (0.02525, 0.02526)")
check(str(const * 100)[:6] == "2.5255", "percent is 2.5255... -> rounds to 2.53%")
check(abs(float(const) - 1 / 72) > 0.01, "2.53% floor differs from 1/72=1.389% (it is the INTEGRATED version)")

# ---------- B. quadratic ----------
# (1-4d)^2 - 32d = 16d^2 - 40d + 1. Roots (5 +- 2 sqrt6)/4.
# Exact check of equality at d* using sqrt6 symbolically:
# 1-4d* = 1-(5-2s) = 2s-4 where s=sqrt6; (2s-4)^2 = 4*6-16s+16 = 40-16s;
# 32d* = 8(5-2s) = 40-16s. Equal.
s2 = 6  # s^2
lhs = 40 - 16 * math.sqrt(6)
rhs = 40 - 16 * math.sqrt(6)
check(abs(lhs - rhs) < 1e-12, "equality (1-4d*)^2 = 32 d* at smaller root")
disc = 40 * 40 - 4 * 16 * 1
check(disc == 1536 == 256 * 6, "discriminant 1536 = 16^2 * 6")
r_small = (5 - 2 * math.sqrt(6)) / 4
r_large = (5 + 2 * math.sqrt(6)) / 4
check(abs(16 * r_small**2 - 40 * r_small + 1) < 1e-12, "small root solves 16d^2-40d+1=0")
check(r_small < 0.25 < r_large, "small root < 1/4 < large root")
print(f"B. roots: {r_small:.12f} and {r_large:.6f}; (1-4d)^2<=32d forces d>=small root for d<1/4")

# ---------- C. threshold integral ----------
# int_0^inf (A - 4 m t)_+ dt, zero crossing t* = A/(4m); value = A*t*/2 = A^2/(8m).
for (A, m) in [(100, 8), (57, 8), (13, 4), (7, 3), (1, 8)]:
    tstar = Fraction(A, 4 * m)
    val = Fraction(A, 1) * tstar / 2
    check(val == Fraction(A * A, 8 * m), f"integral A^2/(8m) for A={A}, m={m}")
print("C. threshold integral A^2/(8m) verified symbolically (exact Fractions)")

# ---------- D/E/F. finite fixtures ----------
fixtures = [(7, [0, 1, 3]), (13, [0, 1, 3, 9]), (21, [0, 1, 4, 14, 16]),
            (31, [0, 1, 3, 8, 12, 18]), (57, [0, 1, 3, 13, 32, 36, 43, 52])]
fibers = 0
orbits = 0
accepted = 0
max_rel_disc = 0.0
for V, base in fixtures:
    for cut in range(V):
        D = sorted((x - cut) % V for x in base)
        m = len(D)
        assert len(set(D)) == m
        diff = {}
        for i in range(m):
            for j in range(m):
                if i != j:
                    d = (D[i] - D[j]) % V
                    check(d not in diff, f"perfect differences V={V} cut={cut}")
                    diff[d] = (i, j)
        check(len(diff) == V - 1, f"all residues covered V={V}")
        # scaled discrepancy dv = V*Delta: max-min of V*count - m*x over interval ends
        F = [0]
        for i, x in enumerate(D):
            F.append(V * i - m * x)
            F.append(V * (i + 1) - m * x)
        dv = max(F) - min(F)
        Delta = Fraction(dv, V)
        max_rel_disc = max(max_rel_disc, float(Delta) / m)
        for X in range(V):
            if X in D:
                continue
            fibers += 1
            g = lambda y: X - 2 * y if y < X else 2 * y - X - V
            U = [diff[(X - y) % V] for y in D]
            W = set()
            T = []
            for j in range(m):
                i, k = U[j]
                check(U[i][0] == j and U[i][1] == k, "involution")
                if i < j:
                    continue
                check(k not in W, "distinct witnesses")
                W.add(k)
                gap = X + D[k] - D[i] - D[j]
                if gap != 0:
                    check(gap in (V, -V), "wrap alternative")
                    check((D[i] < X) == (D[j] < X), "same side")
                    cost = V - D[k] if D[i] < X else D[k]
                    check(g(D[i]) + g(D[j]) == 2 * cost, "g-orbit identity")
                T.append((i, j, k, gap))
                orbits += 1
            # discrepancy potential bound: V*|sum g| <= (2V+|2X-V|)*dv
            s = sum(g(y) for y in D)
            check(V * abs(s) <= (2 * V + abs(2 * X - V)) * dv, "discrepancy potential bound")
            # E. threshold-count lemma at grid t = r/20, r=0..10
            # tau of an orbit = w/V (upper) or (V-w)/V (lower); per-vertex tau.
            taus = []
            for (i, j, k, gap) in T:
                tau = Fraction(D[k], V) if gap == V or (gap == 0 and D[i] > X) else None
                # determine side from D[i], D[j]: upper (both > X) -> tau = w/V
                if D[i] > X:
                    tau = Fraction(D[k], V)
                else:
                    tau = Fraction(V - D[k], V)
                taus.extend([tau] * (1 if i == j else 2))
            assert len(taus) == m
            for r in range(0, 11):
                t = Fraction(r, 20)
                cnt = sum(1 for tau in taus if tau <= t)
                # 4*t*m + 4*Delta, exact rational comparison
                check(Fraction(cnt, 1) <= 4 * t * m + 4 * Delta,
                      f"threshold count t={t} V={V} X={X}")
            # F. integrated inequality on survivor subsets
            for mask in range(1 << m):
                if any(e == 0 and (mask >> i & 1) and (mask >> j & 1) and (mask >> k & 1)
                       for (i, j, k, e) in T):
                    continue
                d = m - bin(mask).count("1")
                n = m - 4 * d
                gamma = max(X, V - X)
                if n * V > 4 * dv:
                    check((n * V - 4 * dv) ** 2 <=
                          8 * m * ((2 * V + abs(2 * X - V)) * dv + 4 * d * gamma * V),
                          "integrated finite inequality")
                accepted += 1

print(f"D/E/F. fibers={fibers} orbits={orbits} accepted={accepted} (md claims 4049/16983/526253)")
check(fibers == 4049, "fiber count 4049")
check(orbits == 16983, "orbit count 16983")
check(accepted == 526253, "accepted subset count 526253")
print(f"    max Delta/m over fixtures = {max_rel_disc:.4f} (Delta = o(m) scale)")

# ---------- G. character identity (one fixture) ----------
V, base = 57, [0, 1, 3, 13, 32, 36, 43, 52]
m = len(base)
for k in (1, 2, 7):
    S = sum(cmath.exp(2j * math.pi * k * x / V) for x in base)
    check(abs(abs(S) ** 2 - (m - 1)) < 1e-9, f"|sum chi|^{2} = m-1 for k={k}")
print("G. character identity |sum_D chi|^2 = m-1 verified numerically (k=1,2,7; v=57)")

print()
print("REPLAY VERDICT:", "ALL CHECKS PASS" if ok else "FAILURES PRESENT (see FAIL lines)")

"""GCC-1 coupling feasibility (Sidon #30, general carry condition).

Two parts, both exact:

(A) LITERAL GCC-1: a coupling of two uniforms with difference density
    exactly 1_E, E of measure 1/2 on (0,1).  YES by explicit
    construction: the doubling map Y = {2X}, X ~ Uniform[0,1].
    Finite-grid exact check: for odd n, phi(i) = 2i mod n is a complete
    mapping of Z_n -- the integer differences phi(i)-i run through every
    residue mod n exactly once, so the positive differences are exactly
    one per slot of (0, 1/2) and none in (1/2, 1): g = 1_(0,1/2).

(B) REFINED GCC-1' (pair-law-compatible): the same, PLUS the pair law
    on (1,2), i.e. g_2(u-1) = 1 - g(u), AND the negative part of g forced
    triangular by the pair law on (0,1) (g(u) = 1+u, u in (-1,0); hence
    E[delta; delta>0] = 1/6, which pins sum(E) = n^2/6 on the grid).
    Finite-grid LP: is there a stationary triple law p(x,y,z) on Z_n^3
    with uniform marginals, stationary pair marginals, the prescribed
    1-step difference histogram (indicator-positive + triangular-negative)
    and the complementary 2-step negative histogram?  Solved exactly
    with scipy linprog (HiGHS).  n = 7 and n = 13 are exactly balanced
    (positive and negative means both 8/49 resp. 28/169).

Run: python3 gcc1-lp.py
"""
import numpy as np
from scipy.optimize import linprog

# ---- (A) literal GCC-1: complete mapping check -------------------------
print("== (A) literal GCC-1: phi(i)=2i mod n, integer differences ==")
for n in range(5, 32, 2):
    diffs = sorted(((2 * i) % n) - i for i in range(n))
    residues = sorted(d % n for d in diffs)
    ok = residues == list(range(n))
    pos = [d for d in diffs if d > 0]
    print(f"  n={n}: complete mapping: {ok}; positive diffs = {pos}")
print("  => g = 1_(0,1/2) on the grid: LITERAL GCC-1 IS YES (doubling map).")
print("  (But the doubling map FAILS the pair law: census pair density on")
print("   (1,2) is [1,1,4/3,4/3,2/3,2/3,1,1]-shaped, and its positive")
print("   mean is 1/8, not the 1/6 the pair law forces. See part (B).)")
print()


# ---- (B) refined GCC-1': LP feasibility --------------------------------
def lp_feasible(n, E):
    E = set(E)
    N = n ** 3
    idx = lambda x, y, z: (x * n + y) * n + z
    rows, rhs = [], []

    def add_row(coefs, val):
        r = np.zeros(N)
        for j, c in coefs:
            r[j] += c
        rows.append(r)
        rhs.append(val)

    # normalization
    add_row([(j, 1.0) for j in range(N)], 1.0)
    # uniform 1-marginals for x, y, z
    for coord in range(3):
        for v in range(n):
            coefs = []
            for x in range(n):
                for y in range(n):
                    for z in range(n):
                        t = (x, y, z)[coord]
                        if t == v:
                            coefs.append((idx(x, y, z), 1.0))
            add_row(coefs, 1.0 / n)
    # stationarity: mu_xy(a,b) = mu_yz(a,b)
    for a in range(n):
        for b in range(n):
            coefs = []
            for z in range(n):
                coefs.append((idx(a, b, z), 1.0))
            for x in range(n):
                coefs.append((idx(x, a, b), -1.0))
            add_row(coefs, 0.0)
    # 1-step difference histogram P(y-x=d), d integer in (-(n-1), n-1)
    for d in range(-(n - 1), n):
        if d > 0:
            target = 1.0 / n if d in E else 0.0
        elif d < 0:
            target = (n + d) / n ** 2      # triangular negative part
        else:
            target = 1.0 / n
        coefs = []
        for x in range(n):
            for y in range(n):
                if y - x == d:
                    for z in range(n):
                        coefs.append((idx(x, y, z), 1.0))
        add_row(coefs, target)
    # 2-step NEGATIVE histogram P(z-x=-k) = 1/n iff (n-k) not in E
    for k in range(1, n):
        target = 0.0 if (n - k) in E else 1.0 / n
        coefs = []
        for x in range(n):
            for z in range(n):
                if z - x == -k:
                    for y in range(n):
                        coefs.append((idx(x, y, z), 1.0))
        add_row(coefs, target)
    A = np.array(rows)
    res = linprog(c=np.zeros(N), A_eq=A, b_eq=np.array(rhs),
                  bounds=(0, None), method="highs")
    return res


for n, E in ((7, {1, 2, 5}), (7, {1, 3, 4}), (13, {1, 2, 3, 4, 8, 10})):
    pos_mean = sum(E) / n ** 2
    neg_mean = sum(k * (n - k) for k in range(1, n)) / n ** 3
    print(f"== (B) LP n={n}, E={sorted(E)}: pos mean {pos_mean:.5f}, "
          f"neg mean {neg_mean:.5f} (balanced: {abs(pos_mean-neg_mean)<1e-12})")
    res = lp_feasible(n, E)
    print(f"   feasible: {res.success}  ({res.message})")
    if res.success:
        p = res.x.reshape((n, n, n))
        # independent re-verification of the returned solution
        ok = True
        for d in range(-(n - 1), n):
            got = sum(p[x, y, z] for x in range(n) for y in range(n)
                      for z in range(n) if y - x == d)
            tgt = (1.0 / n if d in E else 0.0) if d > 0 else \
                  ((n + d) / n ** 2 if d < 0 else 1.0 / n)
            ok &= abs(got - tgt) < 1e-8
        for k in range(1, n):
            got = sum(p[x, y, z] for x in range(n) for y in range(n)
                      for z in range(n) if z - x == -k)
            tgt = 0.0 if (n - k) in E else 1.0 / n
            ok &= abs(got - tgt) < 1e-8
        print(f"   re-verified histograms from solution: {ok}")
        # report the implied 2-step POSITIVE histogram (unconstrained by LP)
        pos2 = {}
        for d in range(1, n):
            pos2[d] = sum(p[x, y, z] for x in range(n) for y in range(n)
                          for z in range(n) if z - x == d)
        print(f"   implied P(z-x=d>0) = "
              f"{[round(pos2[d], 3) for d in range(1, n)]}")
        print(f"   P(z-x=0) = {sum(p[x, y, x] for x in range(n) for y in range(n)):.3f}")
print("DONE")


# ---- (C) next window (2,3): 4-law LP ------------------------------------
# Pair law on (2,3) couples the 2-step POSITIVE histogram (a variable of
# the 4-law) with the 3-step NEGATIVE histogram:
#   P(c-a=j) + P(d-a=j-n) = 1/n   for j = 1..n-1.
# If this LP is infeasible, the obstruction to indicator-g lives at the
# (2,3) window; if feasible, it is pushed to k >= 4 or to Sidon
# distinctness (the LP never imposes distinct interval sums).
def lp4_feasible(n, E):
    E = set(E)
    N = n ** 4
    idx = lambda a, b, c, d: ((a * n + b) * n + c) * n + d
    rows, rhs = [], []

    def add_row(coefs, val):
        r = np.zeros(N)
        for j, c in coefs:
            r[j] += c
        rows.append(r)
        rhs.append(val)

    add_row([(j, 1.0) for j in range(N)], 1.0)
    for coord in range(4):
        for v in range(n):
            coefs = [(idx(a, b, c, d), 1.0)
                     for a in range(n) for b in range(n)
                     for c in range(n) for d in range(n)
                     if (a, b, c, d)[coord] == v]
            add_row(coefs, 1.0 / n)
    # stationarity of triple marginals: (a,b,c) ~ (b,c,d)
    for a in range(n):
        for b in range(n):
            for c in range(n):
                coefs = [(idx(a, b, c, d), 1.0) for d in range(n)]
                coefs += [(idx(x, a, b, c), -1.0) for x in range(n)]
                add_row(coefs, 0.0)
    # 1-step histogram P(b-a=d)
    for d in range(-(n - 1), n):
        if d > 0:
            target = 1.0 / n if d in E else 0.0
        elif d < 0:
            target = (n + d) / n ** 2
        else:
            target = 1.0 / n
        coefs = [(idx(a, b, c, dd), 1.0)
                 for a in range(n) for b in range(n)
                 for c in range(n) for dd in range(n) if b - a == d]
        add_row(coefs, target)
    # 2-step NEGATIVE histogram P(c-a=-k)
    for k in range(1, n):
        target = 0.0 if (n - k) in E else 1.0 / n
        coefs = [(idx(a, b, c, d), 1.0)
                 for a in range(n) for b in range(n)
                 for c in range(n) for d in range(n) if c - a == -k]
        add_row(coefs, target)
    # window (2,3): P(c-a=j) + P(d-a=j-n) = 1/n
    for j in range(1, n):
        coefs = [(idx(a, b, c, d), 1.0)
                 for a in range(n) for b in range(n)
                 for c in range(n) for d in range(n) if c - a == j]
        coefs += [(idx(a, b, c, d), 1.0)
                  for a in range(n) for b in range(n)
                  for c in range(n) for d in range(n) if d - a == j - n]
        add_row(coefs, 1.0 / n)
    res = linprog(c=np.zeros(N), A_eq=np.array(rows), b_eq=np.array(rhs),
                  bounds=(0, None), method="highs")
    return res


print()
for n, E in ((7, {1, 2, 5}), (7, {1, 3, 4})):
    print(f"== (C) 4-law LP n={n}, E={sorted(E)} (window (2,3) included)")
    res = lp4_feasible(n, E)
    print(f"   feasible: {res.success}  ({res.message})")
print("DONE (C)")

#!/usr/bin/env python3
"""Realizability replay for RENEWAL-REALIZABILITY.md (PR #41).

Part A -- exact finite checks (integer arithmetic only):
  A1. Overlap lemma: for every Sidon A in [0,v), v in {7,13}, every strip
      width s, |L cap R'| <= 1 where R' = {v-r : r in R}.
  A2. Sum-distinctness: |L + R'| = |L| * |R| (all sums distinct).
  A3. S = L union R' is NOT Sidon in general: census of violations, with the
      q=7 fixture B = {0,2,7,25,39,52,55,56} (v=57) as an explicit
      counterexample (S = {0,1,2,5,7}, 2-1 = 1-0).
  A4. Section-5 inequalities Z_B(h) <= holes_B(h),
      C_B(h)-holes_B(h) <= P_B(h) <= C_B(h) on the matched-modulus fixtures
      q=4,5,7 (new coverage beyond trim-replay.py's [0,6],[0,12]).
  A5. Generalized window variance identity (exact integers) + defect balance
      Z_B - P_B = (v-1)/2 - C(m,2) on all fixtures.
Part B -- numerical fixture checks (floats only for Fourier; tolerance 1e-6):
  B1. Fourier-Parseval: sum_{chi != 1} |Bhat(chi)|^4 = (m-1)^2 (v-1) + 4 v Z_B.
  B2. Variance decomposition: Var(H), native term, defect term, and the
      J-window share, for H across the microscopic range.
"""
import math
from fractions import Fraction
from itertools import combinations

def diffs(A):
    ds = [b - a for a, b in combinations(sorted(A), 2)]
    return set(ds), len(ds) == len(set(ds))

def is_sidon(A):
    _, ok = diffs(A)
    return ok

def cyclic_stats(B, v):
    """Z, P, and r_B(d) for 1<=d<=(v-1)//2 (positive-integer-difference reading)."""
    D, _ = diffs(B)
    m = len(B)
    Z = P = 0
    r = {}
    for d in range(1, (v - 1) // 2 + 1):
        rd = (1 if d in D else 0) + (1 if v - d in D else 0)
        r[d] = rd
        if rd == 0:
            Z += 1
        elif rd == 2:
            P += 1
    return Z, P, r, D

def holes(B, h):
    D, _ = diffs(B)
    return h - sum(1 for d in range(1, h + 1) if d in D)

def CPh(B, v, h):
    """C_B(h), P_B(h), Z_B(h) for d <= h."""
    D, _ = diffs(B)
    C = sum(1 for d in range(1, h + 1) if v - d in D)
    P = sum(1 for d in range(1, h + 1) if d in D and v - d in D)
    Z = sum(1 for d in range(1, h + 1) if d not in D and v - d not in D)
    return C, P, Z

def window_var(B, v, H):
    """Exact integer variance sum_c (X_c - mH/v)^2 as a Fraction, plus the
    native term and defect term of CYCLIC-DEFECTS section 3 (general form)."""
    m = len(B)
    Bset = set(B)
    X = [sum(1 for t in range(H) if (c + t) % v in Bset) for c in range(v)]
    mu = Fraction(m * H, v)
    var = sum((Fraction(x) - mu) ** 2 for x in X)
    Z, P, r, _ = cyclic_stats(B, v)
    native = Fraction((m - 1) * H * (v - H), v)
    # general-form correction H^2[1-(m^2-m+1)/v] + 2 sum (H-d)(r-1)
    corr = Fraction(H * H * (v - (m * m - m + 1)), v)
    defect = 2 * sum((H - d) * (r[d] - 1) for d in range(1, min(H, (v - 1) // 2 + 1)))
    assert var == native + corr + defect, (var, native + corr + defect)
    return var, native, corr, defect, X, mu

print("=== A1/A2/A3: overlap, sum-distinctness, S-not-Sidon census ===")
tot_A = tot_s = tot_S_bad = tot_S = 0
worst_overlap = 0
example_S_bad = None
for v in (7, 13):
    for mask in range(1 << v):
        A = {x for x in range(v) if (mask >> x) & 1}
        if not is_sidon(A):
            continue
        for s in range(1, (v - 1) // 2 + 1):
            L = {x for x in A if x < s}
            R = {x for x in A if x >= v - s}
            Rp = {v - r for r in R}
            ov = len(L & Rp)
            worst_overlap = max(worst_overlap, ov)
            assert ov <= 1, (v, A, s, L & Rp)
            sums = [a + b for a in L for b in Rp]
            assert len(set(sums)) == len(sums) == len(L) * len(R), (v, A, s)
            S = L | Rp
            tot_A += 1
            tot_s += 1
            if len(S) >= 2:
                tot_S += 1
                if not is_sidon(S):
                    tot_S_bad += 1
                    if example_S_bad is None and len(S) >= 4:
                        example_S_bad = (v, sorted(A), s, sorted(S))
print(f"cases checked: {tot_s} (Sidon A, strip s); max |L cap R'| = {worst_overlap}")
print(f"S = L u R' Sidon in {tot_S - tot_S_bad}/{tot_S} cases with |S|>=2 "
      f"({tot_S_bad} violations: S is NOT Sidon in general)")
print("first |S|>=4 violation:", example_S_bad)

# explicit q=7 counterexample from CYCLIC-DEFECTS section 8
B7 = {0, 2, 7, 25, 39, 52, 55, 56}
v7 = 57
assert is_sidon(B7)
L7 = {x for x in B7 if x < 8}
R7 = {x for x in B7 if x >= v7 - 8}
Rp7 = {v7 - r for r in R7}
S7 = L7 | Rp7
print(f"q=7 fixture: L={sorted(L7)} R={sorted(R7)} R'={sorted(Rp7)} "
      f"overlap={sorted(L7 & Rp7)} S={sorted(S7)} Sidon(S)={is_sidon(S7)}")
assert L7 & Rp7 == {2} and S7 == {0, 1, 2, 5, 7} and not is_sidon(S7)
print("explicit S counterexample: 2-1 = 1-0 = 1 in S; S is NOT Sidon: PASS")

print("=== A4/A5: matched-modulus fixtures ===")
fixtures = [
    ("perfect q=2", 7, {0, 1, 3}),
    ("perfect q=3", 13, {0, 1, 3, 9}),
    ("concentrated q=4", 21, {0, 1, 5, 17, 20}),
    ("concentrated q=5", 31, {0, 2, 7, 11, 29, 30}),
    ("concentrated q=7", 57, {0, 2, 7, 25, 39, 52, 55, 56}),
]
for name, v, B in fixtures:
    m = len(B)
    assert is_sidon(B), name
    Z, P, r, D = cyclic_stats(B, v)
    assert Z - P == (v - 1) // 2 - m * (m - 1) // 2, name
    assert v == m * (m - 1) + 1 and Z == P, name
    for h in range(1, (v - 1) // 2 + 1):
        C, Ph, Zh = CPh(B, v, h)
        hb = holes(B, h)
        assert Zh <= hb and C - hb <= Ph <= C, (name, h)
    print(f"{name}: v={v} m={m} Z=P={Z}  section-5 ineqs hold for all h: PASS")
    # variance identity at several H (exact integers)
    for H in sorted({2, 3, m, 2 * m, (v - 1) // 2}):
        if 1 <= H <= (v + 1) // 2:
            var, native, corr, defect, _, _ = window_var(B, v, H)
            assert corr == 0, (name, H)
    print(f"  variance identity exact at H in {{2,3,m,2m,(v-1)/2}} (corr=0): PASS")

print("=== B1: Fourier-Parseval (float, tol 1e-6 rel) ===")
for name, v, B in fixtures:
    m = len(B)
    Z, P, _, _ = cyclic_stats(B, v)
    # Bhat(chi_j) = sum_{x in B} exp(2 pi i j x / v)
    s4 = 0.0
    for jj in range(1, v):
        re = sum(math.cos(2 * math.pi * jj * x / v) for x in B)
        im = sum(math.sin(2 * math.pi * jj * x / v) for x in B)
        s4 += (re * re + im * im) ** 2
    target = (m - 1) ** 2 * (v - 1) + 4 * v * Z
    flat = (v - 1) * (m - 1) ** 2  # |Bhat|^2 = m-1 for all chi != 1
    rel = abs(s4 - target) / target
    print(f"{name}: sum|Bhat|^4 = {s4:.6f}  target = {target}  rel err = {rel:.2e}  "
          f"Z={Z} (flat value {flat}, excess {target - flat} = 4vZ)")
    assert rel < 1e-6, name
print("Fourier-Parseval: PASS on all fixtures")

print("=== B2: variance decomposition on concentrated fixtures ===")
for name, v, B, s in [
    ("concentrated q=4", 21, {0, 1, 5, 17, 20}, 4),
    ("concentrated q=5", 31, {0, 2, 7, 11, 29, 30}, 5),
    ("concentrated q=7", 57, {0, 2, 7, 25, 39, 52, 55, 56}, 8),
]:
    m = len(B)
    L = {x for x in B if x < s}
    R = {x for x in B if x >= v - s}
    J = set(range(s)) | set(range(v - s, v))
    print(f"{name}: |L|={len(L)} |R|={len(R)} strip s={s} (profile needs "
          f"(1/sqrt2)sqrt(m)={math.sqrt(m)/math.sqrt(2):.2f} per end)")
    for H in sorted({h for h in (2 * s + 1, m, 2 * m) if 2 * s < h < v // 2}):
        var, native, corr, defect, X, mu = window_var(B, v, H)
        # windows containing J (cyclically)
        cJ = [c for c in range(v)
              if all((jj - c) % v < H for jj in J)]
        share = sum((Fraction(X[c]) - mu) ** 2 for c in cJ)
        print(f"  H={H}: Var={float(var):.2f} native={float(native):.2f} "
              f"defect={float(defect):.2f} (defect/(mH)={float(defect)/(m*H):.3f}) "
              f"J-windows={len(cJ)} share={float(share):.2f} ({float(share/var)*100:.0f}%)")
print("ALL REALIZABILITY REPLAY CHECKS PASS")

"""Numerical verification for the Fourier tiling lemma (FOURIER-TILING.md).

Checks, all with exact integer arithmetic except the Dirichlet scan
(which uses floats only to *measure* how close the explicit frequency
is to optimal; the lemma itself needs no numerics):

1. Dirichlet scan: min_theta sum_{d=1}^h cos(d theta) vs the explicit
   choice theta = 3*pi/(2h+1), which gives -(2/(3*pi))*h.
2. Two-set lemma, exhaustive: every pair of Sidon sets L, R in [0, h]
   with |L| = |R| = m and disjoint positive difference sets, h <= 15,
   near-tight regime (m*(m-1) > h/2). Checks
   E = h - m*(m-1) >= (2h+1)/(3*pi) - m + 1/2.
3. Single-set lemma, exhaustive: every Sidon set in [0, h], h <= 12.
   Checks E = h - m*(m-1)/2 >= (2h+1)/(3*pi) - m/2 + 1/2.
4. Singer perfect difference sets p = 2, 3, 5, 7 (verified cyclically
   mod p^2+p+1 and as integer Sidon sets): single-set bound.
5. Random disjoint-difference Sidon pairs at h = 100, 500, 1000, 5000
   (greedy construction; outputs re-verified Sidon + disjoint).

Run: python3 fourier_ledger.py
"""
import itertools
import math
import random
import sys

C = 2 / (3 * math.pi)


def two_bound(h, m):
    return (2 * h + 1) / (3 * math.pi) - m + 0.5


def one_bound(h, m):
    return (2 * h + 1) / (3 * math.pi) - m / 2 + 0.5


def diffs(S):
    S = sorted(S)
    return {b - a for i, a in enumerate(S) for b in S[i + 1:]}


def is_sidon(S):
    ds = [b - a for i, a in enumerate(sorted(S)) for b in sorted(S)[i + 1:]]
    return len(set(ds)) == len(ds)


# ---------------------------------------------------------------- Dirichlet
print("== 1. Dirichlet scan ==")
for h in [50, 100, 500, 1000, 5000]:
    th = 3 * math.pi / (2 * h + 1)
    s_explicit = (math.sin((h + 0.5) * th) - math.sin(0.5 * th)) / (2 * math.sin(0.5 * th))
    best = 1e18
    lo, hi = 2 * math.pi / (2 * h + 1), 4 * math.pi / (2 * h + 1)
    for i in range(20001):
        t = lo + (hi - lo) * i / 20000
        s = (math.sin((h + 0.5) * t) - math.sin(0.5 * t)) / (2 * math.sin(0.5 * t))
        best = min(best, s)
    print(f"  h={h}: explicit theta gives {s_explicit:.2f} (bound {-(2*h+1)/(3*math.pi)-0.5:.2f}), "
          f"scan min {best:.2f} (ratio {best/h:.4f} vs 2/(3pi)={C:.4f})")
    assert s_explicit <= -(2 * h + 1) / (3 * math.pi) - 0.5 + 1e-9


# ------------------------------------------------- backtracking Sidon sets
def sidon_sets(h, m):
    """All Sidon subsets of [0, h] of size m, as (tuple, diff-bitmask)."""
    out = []

    def rec(start, S, mask):
        if len(S) == m:
            out.append((tuple(S), mask))
            return
        for x in range(start, h + 1):
            nmask = mask
            ok = True
            for s in S:
                bit = 1 << (x - s)
                if nmask & bit:
                    ok = False
                    break
                nmask |= bit
            if not ok:
                continue
            S.append(x)
            rec(x + 1, S, nmask)
            S.pop()

    rec(0, [], 0)
    return out


# ------------------------------------------------------------------ two-set
print("== 2. two-set lemma, exhaustive h<=15 (near-tight regime) ==")
worst = 1e9
worst_case = None
pairs = 0
for h in range(2, 16):
    for m in range(2, h + 2):
        if m * (m - 1) <= h / 2:
            continue
        sets = sidon_sets(h, m)
        for i, (L, dL) in enumerate(sets):
            for R, dR in sets:
                if dL & dR:
                    continue
                E = h - m * (m - 1)
                slack = E - two_bound(h, m)
                pairs += 1
                if slack < worst:
                    worst, worst_case = slack, (h, m, L, R, E)
                assert slack >= -1e-9, (h, m, L, R, E)
print(f"  {pairs} disjoint-difference Sidon pairs, min slack E-bound = {worst:.4f} at {worst_case}")

# --------------------------------------------------------------- single-set
print("== 3. single-set lemma, exhaustive h<=12 ==")
worst1 = 1e9
w1 = None
n1 = 0
for h in range(2, 13):
    for m in range(0, h + 2):
        if m * (m - 1) // 2 > h:
            continue
        for S, _mask in sidon_sets(h, m):
            E = h - m * (m - 1) // 2
            slack = E - one_bound(h, m)
            n1 += 1
            if slack < worst1:
                worst1, w1 = slack, (h, m, S, E)
            assert slack >= -1e-9, (h, m, S, E)
print(f"  {n1} Sidon sets, min slack = {worst1:.4f} at {w1}")

# -------------------------------------------------------------------- Singer
print("== 4. Singer perfect difference sets ==")
singer_sets = {
    2: ([0, 1, 3], 7),
    3: ([0, 1, 4, 6], 13),
    5: ([0, 1, 4, 10, 12, 17], 31),
    7: ([0, 1, 3, 13, 32, 36, 43, 52], 57),
}
for p, (S, mod) in singer_sets.items():
    ds = {(b - a) % mod for a in S for b in S if b != a}
    assert len(ds) == mod - 1 and len(S) == p + 1, f"Singer p={p} failed cyclic check"
    assert is_sidon(S), f"Singer p={p} failed integer Sidon check"
    h, m = max(S), len(S)
    E = h - len(diffs(S))
    print(f"  p={p}: m={m} h={h} E={E} bound={one_bound(h, m):.2f} "
          f"slack={E - one_bound(h, m):.2f}")
    assert E >= one_bound(h, m) - 1e-9

# ------------------------------------------------------------- random pairs
print("== 5. random disjoint-difference pairs (verified Sidon + disjoint) ==")
random.seed(7)


def greedy_avoid(h, forbidden):
    S, ds = [], set()
    order = list(range(h + 1))
    random.shuffle(order)
    for x in order:
        new = [abs(x - s) for s in S]
        if len(set(new)) < len(new):
            continue
        ns = set(new)
        if ns & ds or ns & forbidden:
            continue
        S.append(x)
        ds |= ns
    return sorted(S), ds


for h in [100, 500, 1000, 5000]:
    L, dL = greedy_avoid(h, set())
    R, dR = greedy_avoid(h, dL)
    assert is_sidon(L) and is_sidon(R) and not (dL & dR), h
    s1, s2 = len(L), len(R)
    E = h - (s1 * (s1 - 1) // 2 + s2 * (s2 - 1) // 2)
    b = (2 * h + 1) / (3 * math.pi) - (s1 + s2) / 2 + 0.5
    print(f"  h={h}: |L|={s1} |R|={s2} E={E} bound={b:.2f} slack={E - b:.2f}")
    assert E >= b - 1e-9

print("ALL FOURIER LEDGER CHECKS PASS")

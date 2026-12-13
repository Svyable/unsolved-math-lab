#!/usr/bin/env python3
"""Exact checker for the anchored Sidon/153 finite shadow.

Labels: COMPUTATIONAL (finite exhaustive + named controls only).
No epsilon, coefficient, Joint-1, or Joint-2 claim is checked or made.
Uses explicit check() raising, never bare assert, so `python3 -O` runs
the same controls (task requires both modes to pass).
"""
from fractions import Fraction
from itertools import combinations


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def is_sidon(A):
    diffs = [y - x for x in A for y in A if y > x]
    return len(diffs) == len(set(diffs))


def diff_multiset(A):
    return sorted(y - x for x in A for y in A if y > x)


def anchored_count(A, s, W):
    """c_s = |A cap [s, s+W)|."""
    return sum(1 for a in A if s <= a < s + W)


def gram(A, anchors, W):
    """G[s,t] = |{x in [0,W) : x+s in A and x+t in A}|; diagonal is c_s."""
    S = set(A)
    return [[sum(1 for x in range(W) if x + s in S and x + t in S)
             for t in anchors] for s in anchors]


def gram_factor(A, anchors, W):
    """M[s,x] = 1[x+s in A], so G = M M^T exactly: the PSD certificate."""
    S = set(A)
    return [[1 if x + s in S else 0 for x in range(W)] for s in anchors]


def psd_2x2(M):
    """Exact PSD test for a symmetric 2x2 rational matrix."""
    a, b, d = Fraction(M[0][0]), Fraction(M[0][1]), Fraction(M[1][1])
    check(M[1][0] == M[0][1], "matrix not symmetric")
    return a >= 0 and d >= 0 and a * d - b * b >= 0


def main():
    # ---- Positive control: a genuine Sidon set, anchored Gram ----
    A = [0, 1, 4, 10, 12, 17]
    check(is_sidon(A), "positive control A must be Sidon")
    anchors, W = [0, 6], 6
    G = gram(A, anchors, W)
    M = gram_factor(A, anchors, W)
    MMt = [[sum(M[i][x] * M[j][x] for x in range(W)) for j in range(2)]
           for i in range(2)]
    check(G == MMt, f"Gram factorisation G = M M^T failed: {G} vs {MMt}")
    check(G[0][0] == anchored_count(A, 0, W) == 3, "c_0 must be 3")
    check(G[1][1] == anchored_count(A, 6, W) == 1, "c_6 must be 1")
    check(G[0][1] <= 1, "Sidon anchored off-diagonal cap g <= 1")
    check(psd_2x2(G), "anchored Gram must be PSD (exact det >= 0)")
    charge = G[0][0] + G[1][1] + 2 * G[0][1]
    check(charge <= 2 * W + 2 < 4 * W,
          "Sidon charge must beat naive 4W budget for W > 1")
    # Gershgorin shadow: each disc [c_s - g, c_s + g] stays >= -g, and
    # diagonal dominance failure is exactly what the cap controls.
    check(all(G[i][i] - G[i][1 - i] >= -1 for i in range(2)),
          "Gershgorin left endpoint below -1")

    # ---- Positive control: quadratic charge, partial window strict ----
    counts, W = [2, 4], 4
    check(sum(c * c for c in counts) < W * sum(counts),
          "partial window must give strict sumSq < W*sum")

    # ---- Homometric / translation-invariant blindness control ----
    B = [0, 1, 8, 11, 13, 17]
    check(diff_multiset(A) == diff_multiset(B),
          "homometric pair must share the full difference multiset")
    check(anchored_count(A, 0, 5) == 3 and anchored_count(B, 0, 5) == 2,
          "anchored counts must separate the homometric pair: 3 != 2")

    # ---- Falsifier controls: smallest inputs that must be rejected ----
    bad = [0, 1, 2, 3]                      # repeated difference 1
    check(not is_sidon(bad), "falsifier set must not be Sidon")
    Gbad = gram(bad, [0, 1], 3)
    check(Gbad[0][1] == 3 > 1,
          "non-Sidon falsifier must violate the anchored cap g <= 1")
    check(not psd_2x2([[1, 2], [2, 1]]),
          "fake Gram [[1,2],[2,1]] (det -3) must fail the PSD test")
    check(not (sum(c * c for c in [5]) <= 4 * 5),
          "count above window length must violate sumSq <= W*sum")

    # ---- Boundary controls: equality, no strict gain ----
    check(2 * 1 + 2 == 4 * 1, "W = 1: Sidon and naive budgets coincide")
    check(sum(c * c for c in [4, 4]) == 4 * sum([4, 4]),
          "full windows saturate sumSq = W*sum")
    check(sum(c * c for c in [0, 0]) == 4 * sum([0, 0]),
          "empty windows saturate sumSq = W*sum")
    check(sum([]) == 0 and gram(A, [0], 1)[0][0] == 1,
          "empty anchor list / unit window boundary")

    # ---- Exhaustive finite sweep (COMPUTATIONAL, small only) ----
    n_checked = 0
    for r in range(0, 6):
        for A in combinations(range(9), r):
            if not is_sidon(list(A)):
                continue
            for W in range(2, 6):
                for s, t in combinations(range(0, 7), 2):
                    G = gram(list(A), [s, t], W)
                    check(G[0][1] <= 1, f"cap failed A={A} s={s} t={t} W={W}")
                    check(psd_2x2(G), f"PSD failed A={A} s={s} t={t} W={W}")
                    check(G[0][0] + G[1][1] + 2 * G[0][1] <= 2 * W + 2,
                          f"charge failed A={A} s={s} t={t} W={W}")
                    n_checked += 1
    check(n_checked > 1000, f"exhaustive sweep too small: {n_checked}")
    print(f"OK positive/falsifier/boundary controls; "
          f"exhaustive Sidon anchored pairs checked: {n_checked}")
    print("labels: COMPUTATIONAL finite shadow only; "
          "no epsilon/coefficient/Joint claim")


if __name__ == "__main__":
    main()

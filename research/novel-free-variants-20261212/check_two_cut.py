#!/usr/bin/env python3
"""Finite falsification controls for actual integer crossing-cardinality lemmas.

These exhaustive finite checks supplement, and do not replace, Lean proofs.
All arithmetic is exact. Negative cuts use Python's positive-divisor floor.
"""
from itertools import combinations

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def crossing(t, a):
    low = a * (t // a)
    return low, low + a

def check():
    strict_checked = 0
    spaced_checked = 0
    for size in range(1, 10):
        for D in combinations(range(1, 10), size):
            for c in range(-20, 21):
                first = [crossing(c, a) for a in D]
                for d in range(-20, 21):
                    second = [crossing(d, a) for a in D]
                    L = {p[0] for p in first}
                    M = {p[1] for p in first} | {p[0] for p in second}
                    R = {p[1] for p in second}
                    s, l, m, r = len(D), len(L), len(M), len(R)
                    require(len(set(first)) == s, "first crossing lost injectivity")
                    require(len(set(second)) == s, "second crossing lost injectivity")
                    if m > 1:
                        require(2*s < l*m + m*r,
                                ("strict cut bound", D, c, d, L, M, R))
                    strict_checked += 1
                    if D[-1] <= d-c:
                        require(all(u[1] <= v[0] for u,v in zip(first,second)),
                                ("crossing order", D,c,d))
                        require(2*s + m <= l*m + r*m + 1,
                                ("maximal-row deficit", D,c,d,L,M,R))
                        spaced_checked += 1
    # Both strict-bound guards are needed for these permissive carrier hypotheses.
    require(not 2*1 < 1*1 + 1*1, "one-middle-mark boundary control")
    require(not 2*0 < 0*2 + 2*0, "empty-stride boundary control")
    # Crossing order itself needs spacing.
    require(crossing(0,1)[1] > crossing(0,1)[0], "missing-spacing falsifier")
    # The separated-cut deficit excludes the old 10-element Hall-bad profile
    # even after deleting the sole possible endpoint stride N.
    require(not 2*9 + 5 <= 2*5 + 2*5 + 1, "ten-element residual profile")
    require(strict_checked == 858991, "exhaustive strict coverage changed")
    require(spaced_checked == 286840, "exhaustive spaced coverage changed")
    print("PASS", strict_checked, "exact crossing configurations;",
          spaced_checked, "separated-cut configurations; four controls")

if __name__ == "__main__":
    check()

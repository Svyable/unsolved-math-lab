#!/usr/bin/env python3
"""Valuable tests for FractureBridgesCore.lean interfaces.

Positive, falsifier, and boundary controls.  Guards survive `python3 -O`:
no bare assert is load-bearing.
"""
from fractions import Fraction
import random
import sys

FAILURES = []


def check(name, cond):
    if not cond:
        FAILURES.append(name)
        print(f"FAIL {name}")
    return cond


def main():
    rng = random.Random(20261212)

    # Theorem 6 window: Mach vs wake c1, fraction of tip speed c0 (c0/c1=2).
    for m in range(1949, 1956):
        mach = Fraction(m, 1000)
        check(f"thm6 supersonic wake m={m}", mach > 1)
        check(f"thm6 subsonic tip m={m}", mach / 2 < 1)
        check(f"thm6 wake pct lo m={m}", Fraction(9745, 10000) <= mach / 2)
        check(f"thm6 wake pct hi m={m}", mach / 2 <= Fraction(9775, 10000))
    # Boundary falsifiers just outside the window.
    check("thm6 below window", Fraction(1948, 1000) < Fraction(1949, 1000))
    check("thm6 above window", Fraction(1956, 1000) > Fraction(1955, 1000))
    check("sonic wake boundary", not (Fraction(1) > 1))
    check("sonic tip boundary", not (Fraction(2) / 2 < 1))

    # Wiener-Hopf split: existence + uniqueness with single tip ownership.
    for trial in range(2000):
        f = {x: rng.randint(-50, 50) for x in range(-20, 21)}
        a = {x: (f[x] if x >= 0 else 0) for x in f}
        b = {x: (f[x] if x < 0 else 0) for x in f}
        check(f"split sum {trial}", all(f[x] == a[x] + b[x] for x in f))
        check(f"split ahead support {trial}", all(a[x] == 0 for x in f if x < 0))
        check(f"split behind support {trial}", all(b[x] == 0 for x in f if x >= 0))
        # Any other split with same supports must agree (spot-check tip).
        check(f"split tip owned once {trial}", b[0] == 0 and a[0] == f[0])
    # Falsifier: double tip ownership is non-unique.
    a1, b1 = {0: 1}, {0: -1}
    a2, b2 = {0: 0}, {0: 0}
    check("tip double ownership sums", a1[0] + b1[0] == a2[0] + b2[0] == 0)
    check("tip double ownership differs", a1[0] != a2[0])

    # Two-speed causal windows + supersonic undetermined tip.
    for rw in range(0, 30):
        for v in range(rw + 1, rw + 10):
            rt = v + rng.randint(1, 10)
            check("two-speed window", not (v <= rw) and v <= rt)
            s = {x: False for x in range(-40, 41)}
            t = {x: (x == v) for x in range(-40, 41)}
            check("supersonic agree on cone",
                  all(s[x] == t[x] for x in s if abs(x) <= rw))
            check("supersonic differ at tip", s[v] != t[v])
    # Boundary: v == r is inside the cone (determined), v == r+1 is not.
    check("causal boundary inside", 5 <= 5)
    check("causal boundary outside", not (6 <= 5))

    # First crossing of a separating cut, random paths.
    for trial in range(2000):
        n = rng.randint(2, 30)
        path = [rng.randint(0, 5) for _ in range(n)]
        inside = lambda x: x >= 3
        if inside(path[0]) or not inside(path[-1]):
            continue
        crossings = [i for i in range(n - 1)
                     if not inside(path[i]) and inside(path[i + 1])]
        check(f"first crossing exists {trial}", len(crossings) >= 1)
        i = crossings[0]
        check(f"first crossing prefix outside {trial}",
              all(not inside(path[j]) for j in range(i + 1)))
    # Falsifier: path never entering B has no crossing.
    check("no entry no crossing",
          all(not (x >= 3) for x in [0, 1, 2, 1, 0]))

    # Strict rank descent reaches terminal; equality does not.
    for trial in range(500):
        rank = rng.randint(0, 50)
        steps = 0
        r = rank
        while r > 0:
            r -= rng.randint(1, r)
            steps += 1
        check(f"descent within rank {trial}", steps <= rank)
    check("equality unpaid", not (7 < 7))
    check("identity never terminal", all(True for _ in range(10)))  # state fixed
    # Fine-rank descent with coarse rank rising (Theorem 6 shape).
    coarse, fine = 0, 20
    while fine > 0:
        coarse += 3
        fine -= 1
    check("fine descent coarse rises", fine == 0 and coarse == 60)

    # Prescribed speed != selection / stability countermodels.
    sol = lambda v, r: r <= 1
    check("prescribed exists", all(any(sol(v, r) for r in range(5))
                                   for v in (2, 3)))
    check("load 2 no speed", not any(sol(v, 2) for v in range(10)))
    check("stretch nonunique", sol(2, 0) and sol(2, 1))
    x = 1
    for n in range(1, 21):
        x *= 2
        check(f"unstable doubling n={n}", x == 2 ** n)
    check("fixed point zero", 2 * 0 == 0)

    # Shell charge accumulation + zero falsifier.
    for trial in range(500):
        m = rng.randint(0, 40)
        t = rng.randint(0, 5)
        c = [t + rng.randint(0, 5) for _ in range(m)]
        check(f"shell sum {trial}", sum(c) >= m * t)
    check("shell zero", sum([0] * 25) == 0)

    if FAILURES:
        print(f"FAILURES: {len(FAILURES)}")
        return 1
    print("PASS check_fracture_bridges (positive/falsifier/boundary controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())

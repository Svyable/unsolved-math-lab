#!/usr/bin/env python3
"""Finite replay checks for Hexagon 2612.01288 audit. Stdlib only.
These check finite instances of the constructions; they do not prove
the theorem. Exact integer arithmetic throughout."""
from collections import defaultdict
from itertools import combinations
import random

def inner_rows(g, H):
    K = 4 * g
    C = 10 * (H + 1)
    vecs = []
    for t in range(g):
        for i, slope in enumerate(range(4 * t + 1, 4 * t + 5)):
            first = (2, 3, C, 1)[i] * C ** (2 * t)
            vecs.append((first, slope * first))
    agg = defaultdict(int)
    for mask in range(1 << len(vecs)):
        u = sum(vecs[i][0] for i in range(len(vecs)) if mask >> i & 1)
        v = sum(vecs[i][1] for i in range(len(vecs)) if mask >> i & 1)
        agg[(u, v)] += -1 if bin(mask).count("1") % 2 else 1
    rows = [(u, v, s) for (u, v), s in agg.items() if s != 0]
    assert all(abs(s) == 1 for _, _, s in rows), "sign magnitude"
    assert len(rows) == 12 ** g, (len(rows), g)
    assert len({u for u, _, _ in rows}) == len(rows), "distinct u"
    assert (0, 0, 1) in rows
    assert all(0 <= v <= K * u for u, v, _ in rows)
    for k in range(1, K + 1):
        fiber = defaultdict(int)
        for u, v, s in rows:
            fiber[k * u - v] += s
        assert all(x == 0 for x in fiber.values()), ("fiber", k)
    for k in range(K + 1, H + 1):
        proj = [k * u - v for u, v, _ in rows]
        assert len(set(proj)) == len(proj), ("injective", k)
    return len(rows)

def outer_digit():
    # reflection identity + image-count bound, sampled parameters
    for (a, A, R, k, e) in [(7, 30, 20, 1, 1), (11, 100, 50, 3, -2), (5, 1000, 200, 4, 7)]:
        h = k * a + A * e
        proj = lambda z: h * (z + R) - (k * a * z + A * z * z)
        for z in range(-R, R + 1):
            if -R <= e - z <= R:
                assert proj(z) == proj(e - z)
        images = len({proj(z) for z in range(-R, R + 1)})
        N = 2 * R + 1
        assert 4 * images <= 3 * N, (images, N)
    # retained factorization: distinct z,z' with equal proj => h-ja = A(z+z')
    a, A, R, j, h = 7, 30, 20, 2, 37
    proj = lambda z: h * (z + R) - (j * a * z + A * z * z)
    vals = {}
    for z in range(-R, R + 1):
        if proj(z) in vals:
            zp = vals[proj(z)]
            assert h - j * a == A * (z + zp)
        vals[proj(z)] = z

def two_division():
    rng = random.Random(257)
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    for _ in range(20000):
        edges = {frozenset(e) for e in combinations(primes, 2) if rng.random() < 0.3}
        def F(y):
            return sum(1 for e in edges if all(y % p == 0 for p in e))
        def G(p, y):
            return sum(1 for q in primes if q != p and y % q == 0
                       and frozenset((p, q)) in edges)
        # x divisible by d exactly once, q not dividing x
        d, q = rng.sample(primes, 2)
        others = [p for p in primes if p not in (d, q) and rng.random() < 0.5]
        x = d
        for p in others:
            x *= p
        ind = 1 if frozenset((d, q)) in edges else 0
        assert F(x // d) == F(x) - G(d, q * x) + ind

def numerics():
    assert 12000 * 3 ** 40 < 4 ** 40          # 12*(3/4)^40 < 1/1000
    assert 2 * 3 ** 4 < 4 ** 4                 # bits union-bound constant
    # list-size exponent: K^2 * s * (3/4)^(10K), K=4g, decays
    from fractions import Fraction
    vals = [Fraction((4 * g) ** 2 * 12 ** g * 3 ** (40 * g), 4 ** (40 * g))
            for g in range(1, 8)]
    assert all(vals[i] > vals[i + 1] for i in range(len(vals) - 1))
    assert vals[-1] < Fraction(1, 10 ** 6)

if __name__ == "__main__":
    for g, H in [(1, 60), (2, 40)]:
        print(f"inner array g={g}: {inner_rows(g, H)} rows OK")
    outer_digit(); print("outer digit reflection/factorization OK")
    two_division(); print("two-division identity 20000 cases OK")
    numerics(); print("compression numerics OK")
    print("ALL CHECKS PASS")

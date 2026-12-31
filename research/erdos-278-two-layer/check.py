#!/usr/bin/env python3
"""Independent direct edge-subset controls. These are not the all-b proof."""
from itertools import combinations, permutations
from fractions import Fraction

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def counts(b, colors):
    edges = list(colors)
    m2 = sum(colors[e] == colors[f] for e, f in combinations(edges, 2)
             if e[0] != f[0] and e[1] != f[1])
    m3 = sum(colors[(0, i)] == colors[(1, j)] == colors[(2, k)]
             for i, j, k in permutations(range(b), 3))
    return m2, m3

def main():
    total = 0
    for b in (3, 4):
        q = Fraction(1, 3*b)
        expected = 3*b*q - b*(b-1)*q*q
        best = None
        for mask in range(1 << (3*b)):
            colors = {(i, j): (mask >> (i*b+j)) & 1
                      for i in range(3) for j in range(b)}
            m2, m3 = counts(b, colors)
            require((b-2)*m2 == b*(b-1)*(b-2) + 2*m3,
                    f"Counting identity failed at b={b}, mask={mask}")
            value = 3*b*q - m2*q*q + m3*q*q*q
            require(value <= expected, "Matching-polynomial upper bound failed")
            best = value if best is None else max(best, value)
            total += 1
        require(best == expected, "Sharp matching-polynomial value not attained")
        split = {(i, j): i != 0 for i in range(3) for j in range(b)}
        require(counts(b, split) == (b*(b-1), 0), "Row-split equality control")
        print(f"b={b}: {1 << (3*b)} colorings, sharp polynomial value {best}")
    columns = {(i, j): j for i in range(3) for j in range(2)}
    require(counts(2, columns) == (0, 0), "b=2 counterexample failed")
    rainbow = {(i, j): i for i in range(3) for j in range(3)}
    require(counts(3, rainbow) == (0, 0), "Three-color counterexample failed")
    require(0 != 3*2*1, "Three-color binary identity must fail")
    print(f"PASS: {total} binary colorings; b=2 and three-color negative controls")

if __name__ == "__main__":
    main()

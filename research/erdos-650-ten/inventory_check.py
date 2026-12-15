"""Independent exact-arithmetic controls for Inventory.lean.

These finite regressions are not evidence for the unbounded quantifiers.
Every check raises explicitly, so optimization cannot turn off validation.
"""
from fractions import Fraction
from math import isqrt


def require(condition, label):
    if not condition:
        raise RuntimeError(label)


def ceil_sqrt(n):
    k = isqrt(n)
    return k if k*k == n else k+1


def rank(graph):
    owner = {}

    def augment(a, seen):
        for b in graph[a]:
            if b in seen:
                continue
            seen.add(b)
            if b not in owner or augment(owner[b], seen):
                owner[b] = a
                return True
        return False

    return sum(augment(a, set()) for a in graph)


def main():
    profiles = 0
    for left in range(13):
        for middle in range(13):
            for right in range(13):
                for low in range(middle+1):
                    high = middle-low
                    q = min(left*middle, middle*right,
                            (left*low+high*right+left*right)//2)
                    require(9*q <= (left+middle+right)**2,
                            ("inventory", left, middle, right, low, q))
                    profiles += 1
    for t in range(1, 31):
        require(9*t*t == (3*t)**2, ("balanced equality", t))
    payments = 0
    for m in range(11, 201):
        target = min(m, ceil_sqrt(9*(m-1)))
        for s in range(m+1):
            g = ceil_sqrt(9*max(s-1, 0))
            require(target <= m-s+g, ("deficiency payment", m, s, g, target))
            payments += 1
    actual = 0
    for n in range(1, 10):
        for k in range(1, 3*n+1):
            for frac in (Fraction(0), Fraction(1, 2)):
                x = k+frac
                neighbors = {
                    a: [b for b in range(k+1, k+3*n+1)
                        if x < b < x+3*n and b % a == 0]
                    for a in range(1, n+1)
                }
                for mask in range(1, 1 << n):
                    graph = {a: neighbors[a] for a in neighbors
                             if mask & (1 << (a-1))}
                    m = len(graph)
                    union = set().union(*map(set, graph.values()))
                    require(9*max(m-1, 0) <= len(union)**2,
                            ("real neighborhood", n, x, mask))
                    target = min(m, ceil_sqrt(9*max(m-1, 0))) if m > 1 else 1
                    require(rank(graph) >= target,
                            ("actual matching", n, x, mask, target))
                    actual += 1
    endpoint = [b for b in range(2, 4) if b % 1 == 0]
    require(endpoint == [2, 3] and 9 > len(endpoint)**2,
            "the lossless neighborhood inequality must fail")
    require(9*(2-1) > 2**2, "the small-size square claim must fail")
    print("PASS:", profiles, "inventory profiles;", payments,
          "deficiency payments;", actual, "exact real-window graph controls")
    print("PASS: balanced equality and both required falsifiers")


if __name__ == "__main__":
    main()

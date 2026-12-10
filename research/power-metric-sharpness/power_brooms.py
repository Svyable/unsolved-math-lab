"""Independent exact checks for double brooms and graph powers (Python stdlib)."""
from collections import deque
from itertools import combinations
import json


def distances(g, s):
    queue = deque([s])
    d = {s: 0}
    while queue:
        v = queue.popleft()
        for w in sorted(g[v] - d.keys()):
            d[w] = d[v] + 1
            queue.append(w)
    assert len(d) == len(g)
    return d


def make(length, mass):
    n = length + 1 + 2 * mass
    g = [set() for _ in range(n)]
    edges = [(i, i + 1) for i in range(length)]
    edges += [(0, length + i + 1) for i in range(mass)]
    edges += [(length, length + mass + i + 1) for i in range(mass)]
    for a, b in edges:
        g[a].add(b)
        g[b].add(a)
    assert len(edges) == n - 1
    return g


def independent_tree(g, v=0, parent=-1):
    # (largest size, number of maximizers) with vertex in/out.
    on, off = (1, 1), (0, 1)
    for w in g[v] - {parent}:
        take, leave = independent_tree(g, w, v)
        on = (on[0] + leave[0], on[1] * leave[1])
        best = max(take[0], leave[0])
        count = sum(count for size, count in (take, leave) if size == best)
        off = (off[0] + best, off[1] * count)
    return on, off


def one_check(power, length, mass):
    g = make(length, mass)
    D = [distances(g, i) for i in range(len(g))]
    P = [{j for j, d in x.items() if 0 < d <= power} for x in D]
    m = max(map(len, P))
    maximum = [i for i, x in enumerate(P) if len(x) == m]
    d1 = min(D[i][j] for i, j in combinations(maximum, 2))
    dk = min(distances(P, i)[j] for i, j in combinations(maximum, 2))
    longest = 1 + max(max(x.values()) for x in D)  # Connected and n-1 edges => tree.
    yes, no = independent_tree(g)
    best = max(yes[0], no[0])
    u = sum(c for a, c in (yes, no) if a == best) == 1
    assert m == 2 * power - 1 + mass
    assert maximum == [power - 1, length - power + 1]
    assert d1 == length - 2 * (power - 1)
    assert dk == (d1 + power - 1) // power
    assert longest == length + 3
    assert u == (length % 2 == 0)
    assert power * (dk - 1) + 2 <= longest
    return {"power": power, "length": length, "mass": mass, "maximizers": maximum,
            "original_distance": d1, "power_distance": dk, "path_order": longest,
            "unique_maximum_independent_set": u}


def main():
    checks = [one_check(k, L, m) for k in range(1, 9) for m in (2, 3)
              for L in range(2*k+1, 2*k+13)]
    check138 = one_check(2, 14, 2)
    assert check138["path_order"] < 3 * check138["power_distance"]
    print(json.dumps({"cases": len(checks), "double_broom_example_138": check138,
                      "largest_checked_power": 8}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

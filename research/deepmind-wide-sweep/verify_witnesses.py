"""Independent exact replay with only Python stdlib."""
from collections import deque
from itertools import combinations
import json


def distances(adj, x):
    d = {x: 0}
    queue = deque([x])
    while queue:
        u = queue.popleft()
        for v in adj[u] - d.keys():
            queue.append(v)
            d[v] = d[u] + 1
    assert len(d) == len(adj)
    return d


def verify(n, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        assert 0 <= x < y < n
        adj[x].add(y)
        adj[y].add(x)
    ds = [distances(adj, v) for v in range(n)]
    square = [{w for w, d in row.items() if 1 <= d <= 2} for row in ds]
    max_degree = max(map(len, square))
    maxima = [v for v in range(n) if len(square[v]) == max_degree]
    assert len(maxima) >= 2
    delta = min(ds[x][y] for x, y in combinations(maxima, 2))
    delta2 = min(distances(square, x)[y] for x, y in combinations(maxima, 2))
    best = []
    for k in range(n, 0, -1):
        best = [s for s in combinations(range(n), k)
                if all(y not in adj[x] for x, y in combinations(s, 2))]
        if best:
            break

    def max_from(p):
        x = p[-1]
        return max([len(p)] + [max_from(p + (y,)) for y in adj[x]
                               if y not in p and all(y not in adj[z] for z in p[:-1])])

    induced = max(max_from((v,)) for v in range(n))
    factor = 2 + int(len(best) == 1)
    return {'edges': edges, 'n': n, 'induced_path': induced,
            'maximum_independent_sets': best, 'square_max_degree_vertices': maxima,
            'G_distance': delta, 'G_squared_distance': delta2,
            'G_rhs': factor * delta, 'G_squared_rhs': factor * delta2}


def tree_family(ell):
    assert ell % 2 == 1 and ell >= 11
    return (ell + 7, [(i, i+1) for i in range(ell)] +
            [(0, ell+1), (0, ell+2), (ell, ell+3), (ell, ell+4),
             (ell, ell+5), (1, ell+6)])


if __name__ == '__main__':
    small = verify(6, [(0,4),(0,5),(1,4),(1,5),(2,4),(3,5)])
    robust = verify(*tree_family(11))
    assert small['induced_path'] == 5 and (small['G_rhs'], small['G_squared_rhs']) == (6, 3)
    assert robust['induced_path'] == 14 and (robust['G_rhs'], robust['G_squared_rhs']) == (27, 15)
    assert robust['square_max_degree_vertices'] == [1, 10]
    assert len(robust['maximum_independent_sets']) == 1
    print(json.dumps({'six_vertex': small, 'eighteen_vertex': robust}, indent=2, sort_keys=True))

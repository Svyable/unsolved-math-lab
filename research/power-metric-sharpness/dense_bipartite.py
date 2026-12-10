"""Exact metric/power/path replay of the high-minimum-degree variant."""
from power_brooms import distances
import json
from itertools import combinations


def construct(length, r):
    adj = [set() for _ in range(length + 1)]

    def edge(a, b):
        adj[a].add(b)
        adj[b].add(a)

    for i in range(length):
        edge(i, i+1)
    for hub in range(length+1):
        for _ in range(3 if hub == 0 or hub == length else 1):
            start = len(adj)
            adj.extend(set() for _ in range(2*r+1))
            A, B = range(start,start+r), range(start+r,start+2*r+1)
            for a in A:
                edge(hub, a)
                for b in B:
                    edge(a,b)
    return adj


def verify(length, r):
    g = construct(length, r)
    ds = [distances(g,v) for v in range(len(g))]
    assert all((ds[0][a] - ds[0][b]) % 2 for a, ns in enumerate(g) for b in ns)
    assert min(map(len,g)) == r
    sq = [{b for b,d in row.items() if 0<d<=2} for row in ds]
    maxd = max(map(len,sq))
    M = [v for v in range(len(g)) if len(sq[v]) == maxd]
    assert (M,maxd) == ([0,length],7*r+5)
    assert min(ds[a][b] for a,b in combinations(M,2)) == length
    assert min(distances(sq,a)[b] for a,b in combinations(M,2)) == (length+1)//2

    def path(v, used, invalid):
        available = g[v] - used - invalid
        return max([len(used)] + [path(w,used|{w},invalid|g[v]) for w in available])

    assert max(path(v,{v},set()) for v in range(len(g))) == length + 5


if __name__ == '__main__':
    count=0
    for length in range(5,11):
        for minimum in range(2,6):
            verify(length, minimum)
            count+=1
    print(json.dumps({"exact_bipartite_checks":count,"lengths":[5,10],"minimum_degrees":[2,5]},
                     sort_keys=True))

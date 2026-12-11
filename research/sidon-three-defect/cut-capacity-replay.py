"""Exhaustive finite tests of the refined cut capacity, not an asymptotic proof."""
from itertools import combinations

checked = strict = tight = 0
for v, D in [(7, (0, 1, 3)), (13, (0, 1, 3, 9)), (21, (0, 1, 4, 14, 16))]:
    owners = {}
    for a, b in combinations(D, 2):
        d = min(b-a, v-(b-a))
        assert d not in owners
        owners[d] = (a, b)
    assert set(owners) == set(range(1, (v+1)//2))
    outside = sorted(set(range(v))-set(D))
    for k in range(len(D)+1):
        for retained in combinations(D, k):
            R = set(D)-set(retained)
            for n in (1, 2):
                for E in combinations(outside, n):
                    for c in range(v):
                        pos = lambda a: (a-c) % v
                        A = sorted(retained+E, key=pos)
                        pairs = [(pos(b)-pos(a), a, b) for a,b in combinations(A, 2)]
                        if len({d for d,_,_ in pairs}) != len(pairs):
                            continue
                        for w in range(1, (v+1)//2):
                            new = {d for d,a,b in pairs if d<=w and (a in E or b in E)}
                            W = {d for d,(a,b) in owners.items() if d<=w and abs(pos(a)-pos(b))!=d}
                            G = [(d,a,b) for d,(a,b) in owners.items() if d<=w and d not in W]
                            deg = sum((a in R)+(b in R) for _,a,b in G)
                            internal = sum(a in R and b in R for _,a,b in G)
                            freed = {d for d,a,b in G if a in R or b in R}
                            assert new <= W | freed
                            assert len(freed)+internal == deg
                            cap = len(W)+deg-internal
                            assert len(new) <= cap
                            maxdeg = max(sum(x in (a,b) for _,a,b in G) for x in D)
                            old = len(W)+len(R)*maxdeg
                            assert cap <= old
                            checked += 1
                            strict += cap < old
                            tight += len(new) == cap
print(f"checked={checked} strictly_sharper={strict} tight={tight}")

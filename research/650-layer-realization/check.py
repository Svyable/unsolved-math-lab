"""Independent replay by full enumeration and augmenting paths."""
from math import gcd, lcm
from itertools import combinations

def check(condition, message):
    if not condition:
        raise ValueError(message)

X = (0, 1, 3, 4, 7, 8)
Y = (4, 7, 8, 11)
rows = sorted((b-a, a, b) for a in X for b in X if a+b in Y)
check([r[0] for r in rows] == list(range(-8, 9)), "difference labels")

def match_size(graph):
    used = {}
    def augment(i, seen):
        for z in graph[i]:
            if z in seen:
                continue
            seen.add(z)
            if z not in used or augment(used[z], seen):
                used[z] = i
                return True
        return False
    return sum(augment(i, set()) for i in graph)

for P, M, x in [(5,297,166888945433866326962510594098244464), (210,11761,682517114391971200039858216123957337824780459242335388254628624192023)]:
    N = M + 8*P
    D = [M+P*r for r,a,b in rows]
    if P == 210:
        check(all(gcd(u,v)==1 for u,v in combinations(D,2)), "coprime control")
    for y in (x, x+lcm(*D)):
        graph = {d:[c for c in range(1,3*N) if (y+c)%d == 0] for d in D}
        for r,a,b in rows:
            expected = [P*(32+2*a), M+P*(32+a+b), 2*M+P*(32+2*b)]
            check(graph[M+P*r] == expected, "wrong row")
        union = set().union(*graph.values())
        check(len(union)==16 and match_size(graph)==16, "matching")
        check(all(len(row)==3 for row in graph.values()), "three hits")
        check((y+3*N)%D[0]==0 and 3*N not in union, "strict endpoint")
        check((y+1+graph[D[0]][0])%D[0]!=0, "shift mutation")
        check(match_size({d:[z for z in graph[d] if z != min(union)] for d in D})<16, "point deletion")
    print("PASS", N, "17 rows / 16 neighbours / matching 16 / period", lcm(*D))

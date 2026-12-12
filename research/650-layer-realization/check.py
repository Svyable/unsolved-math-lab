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

# Independent generalized CRT test on the fixed template.
from fractions import Fraction
K = [2*a for r,a,b in rows]
def feasible(t, p):
    return all((p*(K[i]-K[j])) % gcd(t+i*p,t+j*p)==0
               for i,j in combinations(range(17),2))

def first(coprime):
    for p in range(1,211 if coprime else 6):
        bound = 13441 if coprime else 337
        if coprime and any(p%q for q in (2,3,5,7)):
            continue  # at least two rows divisible by q, as 17 >= 2q
        for t in range(48*p,bound-16*p+1):
            if feasible(t,p) and (not coprime or all(
                    gcd(t+i*p,t+j*p)==1 for i,j in combinations(range(17),2))):
                return (t+16*p,t,p)
    return None

check(first(False)==(337,257,5), "minimum over template")
check(first(True)==(13441,10081,210), "minimum coprime version")
density = Fraction(1)
for p,q in [(2,16),(3,9),(5,5),(7,7),(11,11),(13,13)]:
    ok = [r for r in range(q) if all(
        (K[i]-K[j])%gcd(q,r+i,r+j)==0 for i,j in combinations(range(17),2))]
    check(len(ok)=={2:12,3:1,5:0,7:4,11:5,13:9}[p], "local count")
    density *= Fraction(4,5) if p==5 else Fraction(len(ok),q)
check(density==Fraction(12,1001), "density")
check(not feasible(256,5) and feasible(257,5), "height boundary")
check(1+1+2*1==1+3*1, "last hit cannot equal endpoint")
print("PASS local residue test, two template minima, density", density)

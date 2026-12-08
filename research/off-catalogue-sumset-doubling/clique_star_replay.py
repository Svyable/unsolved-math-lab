from fractions import Fraction as F
from itertools import combinations

LIMIT = 8
def det(A):
    a,b,c = A
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            -a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))

rows = [((-1,0,0),0), ((0,1,0),0), ((0,0,1),0)]
rows += [((u*v,u*(u-1)//2,v*(v-1)//2),1)
         for u in range(1,LIMIT) for v in range(1,LIMIT-u+1)]

V = set()
for sub in combinations(rows,3):
    A = [a for a,b in sub]
    d = det(A)
    if not d:
        continue
    x = tuple(F(det([[sub[i][1] if j==k else A[i][j] for j in range(3)]
                     for i in range(3)]), d) for k in range(3))
    if all(sum(a*z for a,z in zip(row,x)) <= b for row,b in rows):
        V.add(x)
assert len(V) == 38

sections = []
for c in sorted({x[2] for x in V}):
    S = set()
    for (r,b),(s,e) in combinations(rows,2):
        a,g,u = r
        d,f,v = s
        b -= u*c
        e -= v*c
        delta = a*f-g*d
        if not delta:
            continue
        x,y = F(b*f-g*e,delta), F(a*e-b*d,delta)
        if all(t*x+l*y+z*c <= b for (t,l,z),b in rows):
            S.add((x,y))
    sections.append((c,S))
assert len(sections) == 25

max_rhs = None
checked = 0
for k in range(2,15):
    q = F(k,56)
    for c,S in sections:
        lo = max(t for t,l in S if not l)
        certs = []
        for lam in [lo,*[F(i,12) for i in range(13)]]:
            if lam < lo:
                continue
            M = max([F(0)]+[max(t-lam,0)**2/(-2*l) for t,l in S if l<0])
            rhs = c/2+k*M+(lam*lam/(4*q)-lam if lam>=2*q else -q)
            certs.append(rhs)
        bound = min(certs)
        assert bound <= 0,(k,c,bound)
        max_rhs = bound if max_rhs is None else max(max_rhs,bound)
        checked += 1
assert max_rhs == 0
print(f"{checked} exact rational certificates")

# Exact maximization of the same upper bound when there are only two leaves.
from itertools import product

def solve(A):
    A = [[F(x) for x in row] for row in A]
    d = len(A)
    for i in range(d):
        j = next((j for j in range(i,d) if A[j][i]),None)
        if j is None:
            return None
        A[j],A[i] = A[i],A[j]
        z = A[i][i]
        A[i] = [x/z for x in A[i]]
        for j in range(d):
            if i != j and A[j][i]:
                z = A[j][i]
                A[j] = [a-z*b for a,b in zip(A[j],A[i])]
    return [r[-1] for r in A]

best = None
for c,S in sections:
    for (t1,l1),(t2,l2) in product(S, repeat=2):
        H = [[c,t1,t2],[t1,l1,0],[t2,0,l2]]
        for d in (1,2,3):
            for J in combinations(range(3),d):
                sys = [[H[i][j] for j in J]+[-1,0] for i in J]
                x = solve(sys+[[1]*d+[0,1]])
                if x is None or min(x[:-1]) < 0:
                    continue
                best = x[-1] if best is None else max(best,x[-1])
assert best == F(1,22)
print(f"cover-two sharp ratio: {best/4}")

from itertools import combinations

def diffs(A, v):
    return [(a-b) % v for a in A for b in A if a != b]

def check(V=21):
    fixtures = witnesses = improvements = 0
    best = None
    for v in range(3,V+1):
        for m in range(2,v):
            if m*(m-1) >= v: break
            for B in combinations(range(1,v),m-1):
                D = (0,) + B
                S = set(diffs(D,v))
                if len(S) != m*(m-1): continue
                H = set(range(1,v)) - S
                e, b = len(H), v-m
                U = [sum((x-y)%v in H for y in D) for x in range(v)]
                T = sum((h-j)%v in H for h in H for j in H)
                assert all(U[y] == 0 for y in D)
                assert sum(U) == m*e
                assert sum(u*(u-1) for u in U) == e*(e-1)-T
                W = b*((m-1)*e+e*e-T)-(m*e)**2
                assert W == b*sum(u*u for u in U)-(m*e)**2 >= 0
                candidates = set(range(v)).difference(D)
                for d in range((m-1)//4+1):
                    k = m-4*d
                    R = {x for x in candidates if U[x] >= k}
                    den = b*k-m*e
                    if den > 0:
                        assert len(R)*(den*den+W) <= b*W
                        if k > 1:
                            old = min(b,e*(e-1)//(k*(k-1)))
                            new = b*W//(den*den+W)
                            if new<old and R: 
                                improvements += 1
                                best = best or (v,D,d,len(R),old,new)
                    for kept in combinations(D,m-d):
                        for x in candidates:
                            F = (*kept,x)
                            if len(set(diffs(F,v))) == len(F)*(len(F)-1):
                                assert x in R
                                witnesses += 1
                fixtures += 1
    assert fixtures and witnesses and improvements
    return fixtures,witnesses,improvements,best

if __name__ == '__main__':
    print(check())

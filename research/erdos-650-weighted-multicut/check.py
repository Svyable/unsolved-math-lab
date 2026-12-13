from itertools import combinations, product
from math import lcm, isqrt

def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)

def matching(A, marks):
    owner = {}
    def augment(a, seen):
        for b in marks:
            if b % a or b in seen:
                continue
            seen.add(b)
            if b not in owner or augment(owner[b], seen):
                owner[b] = a
                return True
        return False
    return sum(augment(a, set()) for a in A)

def weights(t):
    k = t // 2
    return ([1 if i % 2 == 0 else 0 for i in range(t-1)] if t % 2 == 0
            else [v for j in range(1,k+1) for v in (k-j+1,j)])

# Exact occupancy checks: the path weights have uniform parity marginals.
profiles = 0
for t in range(3, 9):
    w = weights(t)
    d = [0]*t
    for i, e in enumerate(w):
        d[i] += e; d[i+1] += e
    require(len(set(d[::2])) == len(set(d[1::2])) == 1, (t,d))
    K = (t//2)*((t+1)//2)
    for c in product(range(5), repeat=t):
        s = min([c[i]*c[i+1] for i in range(t-2)] + [1+c[-2]*c[-1]])
        if s >= 2:
            require(sum(c)**2 > 4*K*(s-1), (t,c,s))
        profiles += 1

# Exact interval checks, with both integer starts and noninteger starts.
intervals = 0
for N in range(1, 7):
    L = lcm(*range(1,N+1))
    for t in range(3,7):
        K = (t//2)*((t+1)//2)
        for x2 in range(2, 2+2*L):
            marks = [b for b in range(x2//2+1,(x2+2*t*N-1)//2+1)]
            for s in range(1,N+1):
                for A in combinations(range(1,N+1),s):
                    B = [b for b in marks if any(b%a==0 for a in A)]
                    c = [sum(x2+2*i*N < 2*b <= x2+2*(i+1)*N for b in B) for i in range(t)]
                    require(sum(c)==len(B), (N,t,x2,A,c))
                    require(all(c[i]*c[i+1] >= s for i in range(t-2)), (N,t,x2,A,c))
                    require(c[-2]*c[-1] >= s-1, (N,t,x2,A,c))
                    if s>=2:
                        require(len(B)**2 > 4*K*(s-1), (N,t,x2,A,c))
                    require(matching(A,B)==s, (N,t,x2,A,B))
                    intervals += 1
# The exceptional last-cut loss is real: N=5, x=5, stride N.
require([b for b in range(6,20) if b%5==0] == [10,15], 'open endpoint')
# Even-length integer rounding: for t=4 and each Hall subset s<=18.
for s in range(2,19):
    ceil_sqrt = lambda n: isqrt(n-1)+1
    require(ceil_sqrt(4*s)+ceil_sqrt(4*(s-1))>=s, s)
print(f'PASS {profiles} occupancy profiles; {intervals} actual interval/subset cases; endpoint and f4(18) rounding')

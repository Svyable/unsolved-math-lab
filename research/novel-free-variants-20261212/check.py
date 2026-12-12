from itertools import combinations_with_replacement
from math import gcd, isqrt

def check(ok, label):
    if not ok:
        raise AssertionError(label)

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def two_cut():
    cases = balanced = 0
    for N in range(3, 10):
        for x2 in range(2, 51):
            for mask in range(1, 1 << (N - 1)):
                D = [a for a in range(1, N) if mask >> (a-1) & 1]
                L, M, R = [sorted({b for b in range(x2//2+1, (x2+6*N+1)//2)
                                   if lo < 2*b <= hi and 2*b < x2+6*N and any(b%a == 0 for a in D)})
                           for lo, hi in [(x2,x2+2*N),(x2+2*N,x2+4*N),(x2+4*N,x2+6*N)]]
                p1 = []; p2 = []
                for a in D:
                    u = ((x2+2*N)//(2*a))*a
                    v = ((x2+4*N)//(2*a))*a
                    check(u in L and u+a in M and v in M and v+a in R, 'crossing boundary')
                    p1.append((u,M.index(u+a))); p2.append((M.index(v),v+a))
                l,m,r,s = len(L),len(M),len(R),len(D)
                check(len(set(p1)) == len(set(p2)) == s, 'injectivity')
                check(all(i <= j for (_,i),(j,_) in zip(p1,p2)), 'order')
                check(2*m*s <= 2*l*r+(l+r)*m*(m-1), 'unbalanced rank bound')
                cases += 1
                if l == r:
                    check(m*(l*m-s) >= l*(m-l), 'balanced rank bound'); balanced += 1
    check(2*2*2 > 2*1*1+(1+1)*2*(2-1), 'order-deletion abstract falsifier')
    return cases, balanced

def quadratic():
    cases = 0
    for a in range(1, 31):
        for b in range(-30, 31):
            if gcd(a,b) != 1: continue
            k = 2*a//gcd(2*a,a+b)
            check((b*k)%a == 0 and (k*k+b*k//a)%2 == 0, 'integrality')
            C = (k*k+b*k//a)//2
            rt = next(((r,t) for r in range(k) for t in range(k) if (r*r-t*t-C)%k == 0), None)
            check(rt is not None, 'residue solvability')
            r0,t0 = rt; t = t0+k; r = r0+10*k
            N = (r*r-t*t-C)//k; H = 2*r+k
            x,y,u,v = N,N+H,N+r+k-t,N+r+k+t
            f = lambda z:a*z*z+b*z
            check(N>0 and x<u<v<y and f(x)+f(y)==f(u)+f(v), 'sharp family')
            check(a*H*H >= k*(4*a*N+2*b), 'finite lower bound'); cases += 1
    return cases

def quasi():
    cases = 0
    for k in [12,30,60,100]:
        steps = [s for s in range(k+1,2*k) if prime(s)][:isqrt(k)]
        t = len(steps); p = next(p for p in range(max(3,t),2*max(3,t)+1) if prime(p))
        b = [2*p*i + (i*i)%p for i in range(t)]; Q = 4*k*k+1
        check(len({b[i]+b[j] for i,j in combinations_with_replacement(range(t),2)}) == t*(t+1)//2, 'base Sidon')
        blocks = [[1+Q*b[i]+j*steps[i] for j in range(k)] for i in range(t)]
        A = {x for B in blocks for x in B}
        cross = {x+y for i in range(t) for j in range(i+1,t) for x in blocks[i] for y in blocks[j]}
        check(len(A)==t*k and len(cross)==t*(t-1)//2*k*k and max(A)<=25*(t*k)**2, 'compact block construction')
        cases += 1
    check(len({3*i+3*j for i in range(3) for j in range(3)}) < 9, 'equal-step falsifier')
    return cases

def cubic():
    for t in [127,253,379,505]:
        d = -36*t**3+60*t*t+540*t-60
        check(d%126==0, 'cubic residue')
        N=-d//126
        a=[N+1,N+4*t-5,N+5*t+4]; b=[N+t,N+2*t,N+6*t]
        check(N>0 and len(set(a+b))==6 and max(a+b)<=N+6*t and sum(x**3 for x in a)==sum(x**3 for x in b), 'cubic identity')
    return 4

print('two-cut (all, balanced):', two_cut())
print('quadratic coefficient pairs:', quadratic())
print('quasi-Sidon compact examples:', quasi())
print('three-cube collision families:', cubic())

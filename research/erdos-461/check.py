"""Exact finite checks for FV-461-01. No asymptotic claims from computation."""
from fractions import Fraction as F
from math import prod, isqrt
from collections import Counter

def require(ok, message):
    if not ok:
        raise AssertionError(message)

def primes(t):
    return [p for p in range(2,t) if all(p%d for d in range(2,isqrt(p)+1))]

def power_at_least(p,t):
    q=p
    while q<t:
        q*=p
    return q

def smooth(m,ps):
    z=1
    for p in ps:
        while m%p==0:
            m//=p
            z*=p
    return z

def capped(m,ps,t):
    z=1
    for p in ps:
        u=1
        while u<t and m%(u*p)==0:
            u*=p
        z*=u
    return z

def distinct_cap(xs,t):
    return sum(x>=t for x in xs)+len({x for x in xs if x<t})

windows=0
for t in range(2,9):
    ps=primes(t)
    Q=prod(power_at_least(p,t) for p in ps)
    vals=[capped(m,ps,t) for m in range(Q)]
    full=[smooth(m,ps) for m in range(1,Q+t)]
    freq=Counter(vals)
    V=prod((F(p-1,p) for p in ps),start=F(1))
    for d in range(1,t):
        require(F(freq[d],Q)==V/d,("CRT atom",t,d))
    require(F(sum(v>=t for v in vals),Q)==1-V*sum((F(1,d) for d in range(1,t)),F(0)),("large mean",t))
    for n in range(Q):
        xs=[vals[(n+i)%Q] for i in range(1,t+1)]
        actual=full[n:n+t]
        require(distinct_cap(xs,t)==len(set(actual)),("occupancy",n,t))
        require(len([v for v in actual if v>=t])==len({v for v in actual if v>=t}), ("large collision",n,t))
        windows+=1
    if t<=7:
        for p in ps:
            q=power_at_least(p,t)
            step=Q//q
            inv=pow(step,-1,q)
            for n in range(Q):
                for r in range(q):
                    n2=(n+((r-n)*inv%q)*step)%Q
                    changed=sum(vals[(n+i)%Q]!=vals[(n2+i)%Q] for i in range(1,t+1))
                    require(changed<=2*((t+p-1)//p),("resampling",t,p,n,r))
    print(f"t={t} Q={Q}: exact atoms, collision, occupancy PASS")
require(smooth(2,[2])==smooth(6,[2])==2,"boundary setup")
require(smooth(4,[2,3])==smooth(20,[2,3])==4,"dropped short-interval control")
require(smooth(1,primes(5))==smooth(5,primes(5))==1,"small collision control")
require(len(set([min(4,4),min(8,4)]))==1 and distinct_cap([4,8],4)==2,"naive cap falsifier")
print(f"PASS: {windows} exact windows; CRT atoms, resampling, boundary and falsifiers")

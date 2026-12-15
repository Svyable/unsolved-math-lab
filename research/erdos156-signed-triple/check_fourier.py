"""Exact rational law checks: no floating-point certification."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from random import Random

def need(ok,*context):
    if not ok:
        raise AssertionError(context)

def sidon(A):
    vals=[a+b for a,b in combinations_with_replacement(sorted(A),2)]
    return len(vals)==len(set(vals))

def maximal(A,N):
    return sidon(A) and all(not sidon((*A,x)) for x in range(1,N+1) if x not in A)

def law(A):
    m=len(A)
    c=Counter(a+b-d for a,b,d in product(A,repeat=3))
    return {x:F(n,m**3) for x,n in c.items()}

def uniform(N):
    return {x:F(1,N) for x in range(1,N+1)}

def tv(p,q):
    return sum((abs(p.get(x,0)-q.get(x,0)) for x in p.keys()|q.keys()),F(0))/2

need((F(125,216)+F(2,35))*F(31416,10000)<2,"first grid margin")
need(F(7,18)**3>F(2,35),"second margin")
need(tv(law((1,)),uniform(1))==0,"strict N=1 boundary")
q=uniform(5)
dependent=Counter({x:F(1,5) for x in range(1,6)}) # X1=X2=X3
hetero=Counter({x:F(1,5) for x in range(1,6)}) # independent X1; X2=X3=0
need(tv(dependent,q)==tv(hetero,q)==0,"product/marginal necessity")

def cmul(z,w):
    a,b=z;c,d=w
    return (a*c-b*d,a*d+b*c)
def norm2(z):
    return z[0]**2+z[1]**2
def moment(zs,ws,r):
    if r==2: zs=[cmul(z,z) for z in zs]
    return tuple(sum((w*z[i] for w,z in zip(ws,zs)),F(0)) for i in (0,1))
Z=[(F(4,5),F(3,5)),(F(4,5),-F(3,5))]
W=[F(1,2)]*2
m1,m2=moment(Z,W,1),moment(Z,W,2)
need(m1==(F(4,5),0) and m2==(F(7,25),0),"exact equality control")
need(2*norm2(m1)-1==m2[0],"constraint sharp")

rng=Random(15635)
unit=[(F(1),F(0)),(F(-1),F(0)),(F(0),F(1)),(F(0),F(-1)),*Z,(F(12,13),F(5,13))]
checks=0
for _ in range(1000):
    coeff=[rng.randrange(0,10) for z in unit]
    if not sum(coeff): continue
    w=[F(c,sum(coeff)) for c in coeff]
    a,b=moment(unit,w,1),moment(unit,w,2)
    lower=2*norm2(a)-1
    need(lower<=0 or norm2(b)>=lower**2,"unit moment constraint",coeff)
    checks+=1

lawcount=maxcount=0
for N in range(2,12):
    U=uniform(N)
    for k in range(1,N+1):
        for A in combinations(range(1,N+1),k):
            need(tv(law(A),U)>F(1,35),N,A)
            lawcount+=1
            if maximal(A,N):
                need(35*(N-2*k*k)<17*max(2*N,k**3),N,A)
                maxcount+=1
outside=0
for N in range(2,20):
    U=uniform(N)
    for _ in range(35):
        A=tuple(sorted(rng.sample(range(-N,2*N+1),rng.randrange(1,min(9,3*N+1)))))
        need(tv(law(A),U)>F(1,35),N,A,"outside source support")
        outside+=1
print(f"PASS {checks} exact unit constraints; {lawcount} signed laws; {maxcount} maximal sets; {outside} outside-grid-support laws; boundary and sharpness controls")

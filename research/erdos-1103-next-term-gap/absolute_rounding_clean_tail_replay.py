from fractions import Fraction as F
from itertools import product
from math import comb, prod, isqrt

def head(g):
    return {(0,):(1-g,1-g),(1,):(g,-(1-g))}

def medium(gs,t,r):
    n=len(gs); xs=list(product((0,1),repeat=n))
    assert 1<=r<=n and r*(1-t)<=n*t
    out={y:[F(0),F(0)] for y in xs}
    for x in xs:
        j=sum(x)
        mass=t**j*(1-t)**(n-j)
        delta=(1-t)**n*(-1)**j*F(comb(r,j),comb(n,j)) if j<=r else F(0)
        assert abs(delta)<=mass
        for y in xs:
            prob=F(1)
            for a,b,g in zip(x,y,gs):
                s=(g-t)/(1-t)
                prob*= (F(int(b==1)) if a else (s if b else 1-s))
            out[y][0]+=mass*prob
            out[y][1]+=delta*prob
    for y,(m,d) in out.items():
        assert m==prod(g if a else 1-g for a,g in zip(y,gs))
        assert abs(d)<=m
    assert out[(0,)*n][0]==out[(0,)*n][1]
    return out

blocks=[(head(F(5,9)),1),(head(F(13,25)),1),
        (medium([F(1,3),F(2,5),F(3,8),F(1,3)],F(1,3),2),2),
        (medium([F(1,4),F(2,7),F(1,3)],F(1,4),1),1)]
marginals=[]
for vals,r in blocks:
    n=len(next(iter(vals)))
    cs={}
    for c in product((-1,0,1),repeat=n):
        mass=sum(m for x,(m,d) in vals.items() if all(a==-1 or a==b for a,b in zip(c,x)))
        delta=sum(d for x,(m,d) in vals.items() if all(a==-1 or a==b for a,b in zip(c,x)))
        assert abs(delta)<=mass
        if sum(a!=-1 for a in c)<r: assert delta==0
        cs[c]=mass,delta
    marginals.append(cs)
n=0; z=0
for keys in product(*marginals):
    mass=prod(m[c][0] for m,c in zip(marginals,keys))
    delta=prod(m[c][1] for m,c in zip(marginals,keys))
    assert abs(delta)<=mass
    if any(sum(a!=-1 for a in c)<r for (_,r),c in zip(blocks,keys)):
        assert delta==0
        z+=1
    n+=1
beta=F(1,49)
p0=prod(v[(0,)*len(next(iter(v)))][0] for v,r in blocks)
for s in (-1,1):
    for xs in product(*(v for v,r in blocks)):
        m=prod(v[x][0] for (v,r),x in zip(blocks,xs))
        d=prod(v[x][1] for (v,r),x in zip(blocks,xs))
        inside=m+s*d; outside=(m-beta*inside)/(1-beta)
        assert inside>=0 and outside>=0 and beta*inside+(1-beta)*outside==m
    print('conditional survivor ratio',1+s)
print('cylinders:',n,'forced zeros:',z,'survival probability:',p0)

def mobius(n):
    m=n; sign=1; p=2
    while p*p<=m:
        if m%p==0:
            m//=p; sign=-sign
            if m%p==0:return 0
        p+=1
    return -sign if m>1 else sign

def sf(n):
    return all(n%(d*d)!=0 for d in range(2,isqrt(n)+1))

mus=[0]+[mobius(d) for d in range(1,13)]
primes=[2,3,5,7,11]
checks=0
for D in range(1,13):
    for N in range(1,41):
        for H in range(1,31):
            u=sum(sum(mus[d] for d in range(1,D+1) if x%(d*d)==0)**2 for x in range(N+1,N+H+1))
            sq=sum(sf(x) for x in range(N+1,N+H+1))
            clean=sum(not sf(x) and all(x%(p*p) for p in primes if p<=D) for x in range(N+1,N+H+1))
            assert clean<=u-sq
            checks+=1
print('Möbius interval checks:',checks)

from itertools import combinations
from math import comb, factorial
from collections import Counter
from fractions import Fraction

def dif(A):
    x=[b-a for a,b in combinations(sorted(A),2)]
    return set(x),len(x)==len(set(x))

counts=Counter()
for v in (7,13):
    for mask in range(1<<v):
        A={i for i in range(v) if mask>>i&1}
        DA,ok=dif(A)
        if not ok: continue
        for h in range(1,(v-1)//2+1):
            short=[(x,y) for x,y in combinations(sorted(A),2) if y-x<=h]
            long=[(x,y) for x,y in combinations(sorted(A),2) if y-x>=v-h]
            long_short=[(x,y) for x,y in short if v-(y-x) in DA]
            for w in range(1,h+1):
                M=sorted(x for x in A if w<=x<v-w); Mset=set(M); K=len(M)
                deg=[sum(x in edge for edge in short) for x in M]
                degmax=max(deg,default=0)
                e1=sum(len(Mset.intersection(edge))==1 for edge in short)
                e2=sum(len(Mset.intersection(edge))==2 for edge in short)
                for d in range(K+1):
                    num=comb(K,d); ss=ss2=ii=lost=longlost=duplost=0
                    for pp in combinations(M,d):
                        P=set(pp); B=A-P; DB,_=dif(B)
                        S=sum(deg[i] for i,x in enumerate(M) if x in P)
                        I=sum(x in P and y in P for x,y in short)
                        J=sum(d0 not in DB for d0 in DA if d0<=h)
                        assert J==S-I
                        C=sum(v-d0 in DB for d0 in range(1,h+1))
                        Z=sum(d0 not in DB and v-d0 not in DB for d0 in range(1,h+1))
                        Dup=sum(d0 in DB and v-d0 in DB for d0 in range(1,h+1))
                        H=h-sum(d0 in DB for d0 in range(1,h+1))
                        assert H==Z+C-Dup
                        ss+=S; ss2+=S*S; ii+=I; lost+=J
                        longlost+=len(long)-C
                        duplost+=sum((x in P or y in P) for x,y in long_short)
                        counts['trim identities']+=1
                    if K:
                        assert ss*K==num*d*sum(deg)
                        assert (num*ss2-ss*ss)<=num*num*d*degmax**2
                        assert K*longlost<=num*2*d*len(long)
                        assert K*duplost<=num*2*d*len(long_short)
                        if K>=2:
                            assert ii*K*(K-1)==num*d*(d-1)*e2
                            assert lost*K*(K-1)==num*(d*(K-1)*(e1+2*e2)-d*(d-1)*e2)
                    else:
                        assert ss==ss2==ii==lost==longlost==duplost==0
                    counts['sampling moment cases']+=1
assert dict(counts)=={'trim identities':68265,'sampling moment cases':40767}
print(dict(counts))

# Exact exponential lower and upper bounds: positive Taylor coefficients
# and geometric domination of all terms in the tail.
F=Fraction
bounds={}
for s,sign in [(F(1,4),1),(F(1,2),-1),(F(3,4),-1),(F(99,100),1)]:
    n=12
    lo=sum(s**i/F(factorial(i)) for i in range(n+1))
    hi=lo+(s**(n+1)/factorial(n+1))/(1-s/F(n+2))
    L=(1+s)*lo/2-8*s/3; U=(1+s)*hi/2-8*s/3
    assert (L>0 if sign>0 else U<0)
    bounds[s]=(L,U)
    print(s, float(L), float(U), 'positive' if sign>0 else 'negative')
assert bounds[F(1,4)][0]-bounds[F(1,2)][1]>F(2326,10000)
assert bounds[F(99,100)][0]-bounds[F(3,4)][1]>F(1854,10000)
print('Exact sign and annulus bounds pass.')

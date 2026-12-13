#!/usr/bin/env python3
"""Exact rational controls for the harmonic and sharper-coverage attacks."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter
from random import Random

def require(ok, message):
    if not ok:
        raise AssertionError(message)

def harmonics(p):
    a = sum(w*u for w,u,v in p)
    b = sum(w*v for w,u,v in p)
    c = sum(w*(u*u-v*v) for w,u,v in p)
    d = sum(2*w*u*v for w,u,v in p)
    return a*a+b*b,c*c+d*d

margin1 = Q(223,385)-Q(5,6)**3
margin2 = Q(7,18)**3-Q(2,35)
require(margin1==Q(43,83160) and margin2==Q(341,204120), "strict harmonic margins")
t,s=harmonics([(Q(1,2),Q(4,5),Q(3,5)),(Q(1,2),Q(4,5),-Q(3,5))])
require(t==Q(16,25) and s==(2*t-1)**2==Q(49,625), "sharp equality")
t,s=harmonics([(Q(1),Q(2),Q(0))])
require(s<(2*t-1)**2, "unit-disk hypothesis is essential")

rng=Random(15635)
relevant=0
for _ in range(4000):
    weights=[rng.randrange(1,30) for _ in range(rng.randrange(1,9))]
    den=sum(weights)
    p=[]
    for w in weights:
        x=Q(rng.randrange(-12,13),rng.randrange(1,14))
        r=Q(rng.randrange(0,13),12)
        u=r*(1-x*x)/(1+x*x)
        v=r*2*x/(1+x*x)
        require(u*u+v*v<=1, "unit disk generator")
        p.append((Q(w,den),u,v))
    t,s=harmonics(p)
    if t>=Q(1,2):
        require(s>=(2*t-1)**2, "harmonic Jensen")
        relevant+=1

# Finite controls for the proposed all-r power-mean transfer.
powers=0
for r in range(3,100,2):
    for j in range(1001):
        a=Q(j,1000)
        if a**r>=Q(223,385):
            require((2*a*a-1)**r>Q(2,35), "all-r harmonic transfer")
            powers+=1

def sidon(A):
    sums=[a+b for i,a in enumerate(A) for b in A[i:]]
    return len(sums)==len(set(sums))
count=0
for n in range(1,14):
    for k in range(1,n+1):
        for A in combinations(range(1,n+1),k):
            if not sidon(A) or any(sidon(tuple(sorted((*A,x)))) for x in range(1,n+1) if x not in A):
                continue
            E={2*a-b for a,b in product(A,repeat=2)}|{(a+b)//2 for a,b in combinations(A,2)}
            C=Counter(a+b-c for a,b,c in product(A,repeat=3))
            require(len(E)<=k*k+k*(k-1)//2,"sharp exception budget")
            require(all(C[x]>=2 for x in range(1,n+1) if x not in E),"sharp double coverage")
            count+=1
print(f"PASS: harmonic margins {margin1}, {margin2}; 4000 rational laws ({relevant} nonvacuous), sharp equality and unit-disk falsifier; {powers} all-r controls; {count} exhaustive maximal sets")

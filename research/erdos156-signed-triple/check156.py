from fractions import Fraction as F
from collections import Counter
from itertools import combinations, product
from random import Random
import sys

def require(b, msg):
    if not b: raise AssertionError(msg)

def sidon(A):
    s = [a+b for i,a in enumerate(A) for b in A[i:]]
    return len(s)==len(set(s))

def maximal(A,N):
    return sidon(A) and all(not sidon(tuple(sorted((*A,x)))) for x in range(1,N+1) if x not in A)

def check(A,N):
    m=len(A); require(m>0 and maximal(A,N), 'input not maximal Sidon')
    C=Counter(a+b-c for a,b,c in product(A, repeat=3))
    E=set(A) | {2*a-b for a,b in product(A,repeat=2)} | {(a+b)//2 for a,b in combinations(A,2) if (a+b)%2==0}
    E &= set(range(1,N+1))
    require(len(E)<=2*m*m, 'exception bound')
    # Match Lean's conservative exception set, which also includes rounded midpoints.
    Elean=({2*a-b for a,b in product(A,repeat=2)} |
           {(a+b)//2 for a,b in product(A,repeat=2)}) & set(range(1,N+1))
    require(E <= Elean and len(Elean)<=2*m*m, 'Lean exception adapter')
    require(all(C[x]>=2 for x in range(1,N+1) if x not in Elean), 'Lean double coverage')
    require(all(C[x]>=2 for x in range(1,N+1) if x not in E), 'coverage')
    mu=F(sum(A),m*N)
    v=sum((F(a,N)-mu)**2 for a in A)/m
    k=sum((F(a,N)-mu)**4 for a in A)/m
    vv=sum(c*(F(x,N)-mu)**2 for x,c in C.items())/m**3
    kk=sum(c*(F(x,N)-mu)**4 for x,c in C.items())/m**3
    require(vv==3*v and kk==3*k+18*v*v and 3*kk>=7*vv*vv, 'moment identity')
    overlap=sum(min(F(C[x],m**3),F(1,N)) for x in range(1,N+1))
    require(overlap>=F(N-len(E))*min(F(1,N),F(2,m**3)), 'TV domination')
    if N>=100:
        require(overlap<F(1199,1200), 'quartic TV separation')
        require(2400*(N-2*m*m)<1199*max(2*N,m**3), 'quartic finite theorem')
        require(1200*(2*N-3*m*m+m)<1199*max(2*N,m**3), 'written sharper exceptions')
        require(overlap<F(1999,2000), 'original TV separation')
        require(4000*(N-2*m*m)<1999*max(2*N,m**3), 'finite theorem')

lo=F(1,12)-F(1,120000)-F(3,2000)
hi=F(1,80)+F(1,2)*F(3,2000)**2+F(3,2000)**4+F(6,2000)
require(F(7,3)*lo**2>hi, 'strict rational contradiction')
require(F(1507,1000)**2<3 and F(1507,1000)**4<6, 'support bounds')
count=0
for N in range(1,14):
    for k in range(1,N+1):
        for A in combinations(range(1,N+1),k):
            if maximal(A,N): check(A,N); count+=1
rng=Random(156)
for N in [100,101,127,256,1000]:
    for _ in range(10):
        xs=list(range(1,N+1)); rng.shuffle(xs); A=()
        for x in xs:
            B=tuple(sorted((*A,x)))
            if sidon(B): A=B
        check(A,N)
# Correlated copies violate the iid moment bound (the exact uniform law).
N=100; v=F(N*N-1,12*N*N); k=F((N*N-1)*(3*N*N-7),240*N**4)
require(3*k<7*v*v,'dependence falsifier')
print(f'PASS: {count} exhaustive maximal sets (N<=13), 50 seeded maximal sets (100<=N<=1000), exact arithmetic, quartic finite inequality, rounded-exception adapter and dependence falsifier; original margin={F(7,3)*lo**2-hi}')

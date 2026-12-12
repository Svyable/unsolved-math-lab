#!/usr/bin/env python3
"""Exact tests of the moment/TV mechanism and essential hypotheses."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product

def require(ok, message):
    if not ok:
        raise AssertionError(message)

def expectation(law, f):
    return sum((p*f(x) for x,p in law.items()), Q(0))

def signed_sum(p,q,r):
    out=defaultdict(Q)
    for x,y,z in product(p,q,r):
        out[x+y-z] += p[x]*q[y]*r[z]
    return dict(out)

def moments(law):
    mu=expectation(law,lambda x:x)
    return mu, expectation(law,lambda x:(x-mu)**2), expectation(law,lambda x:(x-mu)**3), expectation(law,lambda x:(x-mu)**4)

def witness(z):
    return z**4-Q(7,18)*z**2+Q(7,432)

def tv(p,q):
    return sum((abs(p.get(x,Q(0))-q.get(x,Q(0))) for x in p.keys() | q.keys()),Q(0))/2

sharp={Q(1,3):Q(1,2),Q(2,3):Q(1,2)}
sharp_sum=signed_sum(sharp,sharp,sharp)
mu,v,third,k=moments(sharp_sum)
require((mu,v,k)==(Q(1,2),Q(1,12),Q(7,432)),"sharp two-point control")
require(expectation(sharp_sum,lambda x:witness(x-mu))==0,"sharp polynomial zero")

p={Q(-1,6):Q(1,2),Q(1,6):Q(1,2)}
q={Q(-1,3):Q(1,8),Q(0):Q(3,4),Q(1,3):Q(1,8)}
r={Q(-1,12):Q(4,5),Q(1,3):Q(1,5)}
for law in (p,q,r):
    mm=moments(law)
    require(sum(law.values())==1 and mm[0]==0 and mm[1]==Q(1,36),"equal variance laws")
y=signed_sum(p,q,r)
mu,v,third,k=moments(y)
require((v,k,3*k-7*v*v)==(Q(1,12),Q(35,1728),Q(7,576)),"heterogeneous skew control")

grid={Q(i,100):Q(1,100) for i in range(1,101)}
mu,v,third,k=moments(grid)
require(third==0 and 3*k<7*v*v,"uniform kurtosis falsifier")
require(expectation(grid,lambda x:witness(x-mu))<0,"uniform polynomial negative")
# Independence removed: X1=X2=X3=U, so signed sum is U exactly.
require(tv(grid,grid)==0,"coupled-law falsifier")
# Equal variance removed: independent U,0,0 also gives U exactly.
require(signed_sum(grid,{Q(0):Q(1)},{Q(0):Q(1)})==grid,"unequal-variance falsifier")

for left,right in ((sharp_sum,grid),(y,grid),(grid,grid)):
    support=left.keys() | right.keys()
    overlap=sum((min(left.get(x,Q(0)),right.get(x,Q(0))) for x in support),Q(0))
    require(tv(left,right)==1-overlap,"half-L1 overlap normalization")
    lo,hi=min(support),max(support)
    diff=expectation(left,lambda x:x)-expectation(right,lambda x:x)
    require(abs(diff)<=(hi-lo)*tv(left,right),"bounded test-function comparison")

radius=Q(377,250)
osc=radius**4-Q(7,18)*radius**2+Q(49,1296)
margin=Q(1,270)-Q(1,9*400**2)-Q(1,400**4)-Q(13,3600)
require(osc<Q(13,3) and margin==Q(63519973,691200000000) and margin>0,"quartic exact certificate")
require(Q(2400,1199)>Q(4000,1999)>2,"strict coefficient improvement")

def triples(A,x):
    return [(a,b,c) for a,b,c in product(A,repeat=3) if a+b-c==x]
require(len(triples([1,3],2))==0,"midpoint exception essential")
require(len(triples([1,2],3))==1,"diagonal exception essential")
require(len(triples([1,2,4],5))==2,"genuine double-coverage control")
print("PASS: sharp boundary, nonidentical equal-variance laws, dependence and unequal-variance falsifiers, finite TV identities, rational quartic margin, and coverage exceptions")

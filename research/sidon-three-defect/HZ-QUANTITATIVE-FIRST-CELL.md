# Quantitative first-cell inverse saturation penalty

Independent follow-up to PR #38, current inspected head 03967b09dcc816b8e03090ccf42f137b465a980c (HZ-FIRST-CELL-INVERSE.md). Canonical AGENTS.md main blob 6f3b9eab03dd442afa5014603b950a9f7841450e and local AGENTS.md blob eebab78d37ce71e6f76205db73c878e99fa89ea7 read. The first-cell inverse was already recorded by a concurrent worker; this supplement proves a quantitative extension instead of duplicating its qualitative result. Written proof and exact finite replay, not Lean-certified, independently audited or a historical novelty claim. No external search, release or submission.

## 1. Spec and dependency ledger

For an ordinary Sidon set A in [0,N-1] of size k, all positive integer differences of unordered distinct pairs are unique. Let k=sqrt(N)+c_N N^(1/4), with c_N bounded and c_N>=0 (the latter is sufficient for testing sequences near the upper coefficient; negative c_N cannot approach it). Use the pinned fixed symmetric HZ certificate, with grid m=128, parameters a,b, kappa=sqrt(a/b), gamma=sqrt(ab), and admissible width H=kappa N^(3/4)+O(1), H a multiple of m. Use the three-defect identity of README.md, its P,M,V,D,B, and the exact block convention in HZ-FIRST-CELL-INVERSE.md. Target: establish a uniform explicit lower bound on liminf (N^(1/4)/2)V exceeding 10^(-12). This suffices for a strict deficit relative to gamma, not relative to the stronger registered coefficient 2sqrt(2)/3. Missing full target: a penalty exceeding gamma-2sqrt(2)/3 on all potentially extremal sequences, or a separate obstruction at the registered coefficient. Dependencies: finite linear endpoint budget, finite first-cell projection bound, exact certificate arithmetic, asymptotic passage. No matched cyclic modulus, Singer assumption, or Umaru profile transfer.

## 2. Exact two-scale linear budget

For integers 1<=s<=h<N, let l=|A intersect [0,s-1]| and r=|A intersect [N-s,N-1]|. Let X_j count A in [j-h+1,j] for j=0,...,N+h-2, and mu=kh/(N+h-1). Counting ordered pairs at positive integer differences gives

    sum_j (X_j-mu)^2
      = kh + 2 sum_(d in Delta(A), d<h) (h-d) - (kh)^2/(N+h-1)
      <= U_h := kh + h(h-1) - (kh)^2/(N+h-1).

The h-s+1 windows containing the entire left strip have indices s-1,...,h-1. Those containing the right strip have indices N-1,...,N-s+h-1. These families are disjoint because h<N. In each family the occupancy is at least the corresponding endpoint population. The positive part accounts for populations below mu. Hence

    (h-s+1)[(l-mu)_+^2+(r-mu)_+^2] <= U_h.

Since the function x -> (x-mu)_+^2 is convex, this implies

    (l+r)/2 <= mu + sqrt(U_h/(2(h-s+1))).              (1)

Finite replay initially allowed h=N and found overlapping families; the condition h<N is necessary for this argument and is retained. It holds automatically at the asymptotic scales below.

Fix constants beta>sigma>0, h=floor(beta N^(3/4)), s=floor(sigma N^(3/4)), for N large enough that s>=1. Uniformly for bounded c_N>=0,

    mu/N^(1/4) = beta+o(1),
    U_h/N^(5/4) = beta+beta^3-2c_N beta^2+o(1)
                <= beta(1+beta^2)+o(1).

These follow by expanding k^2/(N+h-1)=1+(2c_N-beta)N^(-1/4)+O(N^(-1/2)) and h=beta N^(3/4)+O(1). Therefore

    (l+r)/(2N^(1/4)) <= C(beta,sigma)+o(1),
    C(beta,sigma)=beta+sqrt(beta(1+beta^2)/(2(beta-sigma))).     (2)

No endpoint population equality is assumed.

## 3. Exact first-cell projection penalty

Let t=H/m, c=P/M. For a channel r with symmetric probability kernel p_r and mirrored weights, on the first cell (indices j=0,...,t-1)

    u_r(j) = (p_r0/t) |A intersect [0,j]|,   Q_r(j)=w_r0.

The rightmost cell has the reflected identity. If s<=t and the two length-s segments of the convolution support are disjoint (automatic here since 2s<N for large N), their total u_r mass is <= s(p_r0/t)(l+r). Cauchy-Schwarz on these 2s entries, or Jensen with a positive part, gives

    V >= 2s sum_r lambda_r [c w_r0 - (p_r0/t)(l+r)/2]_+^2.    (3)

This finite inequality uses nonnegative p_r0 and c,w_r0. Since P>=k and M=N+bH-1, sqrt(N)c>=sqrt(N)k/M=1+o(1). Combining (2), (3), t=H/m, and s~sigma N^(3/4) gives the unconditional asymptotic bound within the pinned setup

    liminf N^(1/4)V/2
      >= sigma sum_r lambda_r [w_r0 - (m p_r0/kappa) C(beta,sigma)]_+^2.  (4)

This requires only bounded nonnegative c_N, not saturation of V. The lower bound is also valid on every subsequence satisfying those assumptions. The other two three-defect terms are nonnegative.

## 4. Exact rational witness for a positive quantitative floor

Pinned certificate JSON:
https://github.com/Svyable/erdos-30/blob/7a6e76d582aa4eb12bc9265c8654b1faea418239/research/hou-zhao-optimize/certs/cert_m128_L6_R8.json
blob efd32a07e0302cf66098d815a73afeb48afb1646. Recomputed

    a=258309682557403973281115232849/195312500000000000000000000000
    b=2150863826770345232787344924316097/3200000000000000000000000000000000

Choose beta=7/5000, sigma=1/200000, U=71/100, kappa_lo=14027/10000. The following checks use exact rational arithmetic:

    U>beta>sigma>0,
    2(beta-sigma)(U-beta)^2 > beta(1+beta^2),
    a>b*kappa_lo^2,
    kappa_lo>m*sigma.

Thus C(beta,sigma)<U, kappa>kappa_lo, and s<t eventually. Every row has positive residual R_r=w_r0-m*p_r0*U/kappa_lo. Substituting the smaller rational residuals in (4) yields

    eta = sigma sum_r lambda_r R_r^2
        = 3980751995673082464920659834322797/
          3935134580000000000000000000000000000000000000
        > 1/10^12.

The decimal is approximately 1.0115923394094142e-12. This proves the explicit (non-record) fixed-certificate coefficient bound limsup c_N <= gamma-eta, using the three-defect identity. To justify applying it to the extremal function, if limsup c_N<=0 there is nothing to prove; otherwise choose a bounded nonnegative subsequence approaching the limsup (the fixed feasible HZ bound makes it bounded). No inference of a gap uniform over certificate grids.

The proof does not improve the registered 2sqrt(2)/3 coefficient: gamma minus that coefficient is approximately 2.8337666e-5, over seven orders of magnitude larger than eta. It proves a quantitative obstruction to literal saturation, but not inverse saturation at the registered coefficient or a full-range microscopic Singer gap. The correct next target is to derive a penalty at the required scale by additional joint constraints on many cells / on actual integer difference filling, or bypass HZ via a native obstruction at the registered coefficient. Do not treat arbitrarily large cyclic defect counts at a matched cardinality as short missing integer differences at the unmatched cardinality of an extremizer.

## 5. Replay (executed)

The full 769 covering inequalities, normalization, symmetry, positivity, eight first-cell atom inequalities, and all rational comparisons above were independently executed in BigInt arithmetic using the fetched pinned JSON. Least cover slack is zero at the bulk index 768. The local Python 3 finite replay below passed 85008 window/endpoint cases and 14163 first-cell projection cases after adding h<N. It tests every ordinary Sidon set of size 1..4 in intervals N=2..16 (not all sizes), window h<=5, and seeded symmetric kernels with arbitrary positive projection weights. It supplements the symbolic proof. Neither lean nor lake is on local PATH; no kernel build or axiom audit.

Exact certificate replay with Python 3 standard library, pass the pinned JSON path as argv[1]:

```python
import json, sys
from fractions import Fraction as F
j=json.load(open(sys.argv[1])); m=j['m']; L=j['L']
l=[F(x,j['lambda_den']) for x in j['lambda']]
p=[[F(x,j['kernel_den']) for x in row] for row in j['kernels']]
w=[[F(x,j['weight_den']) for x in row] for row in j['weights']]
assert sum(l)==1 and all(z>0 for z in l)
assert all(len(row)==m and sum(row)==1 and row==row[::-1]
           and min(row)>=0 for row in p)
assert all(len(row)==m*L and min(row)>=0 for row in w)
slacks=[]
for q in range(m*L+1):
    slacks.append(sum(z*sum(x*(wr[q+i] if q+i<m*L else 1)
                            for i,x in enumerate(pr))
                      for z,pr,wr in zip(l,p,w))-1)
assert min(slacks)>=0
a=m*sum(z*sum(x*x for x in row) for z,row in zip(l,p))
b=1+F(2,m)*sum(z*sum(x*x-1 for x in row) for z,row in zip(l,w))
assert a>0 and b>0
assert all(2*a*wr[0]**2>b*m*m*pr[0]**2 for pr,wr in zip(p,w))
beta,sigma,U,klo=F(7,5000),F(1,200000),F(71,100),F(14027,10000)
assert U>beta>sigma>0
assert 2*(beta-sigma)*(U-beta)**2>beta*(1+beta**2)
assert a>b*klo*klo and klo>m*sigma
R=[wr[0]-m*pr[0]*U/klo for pr,wr in zip(p,w)]
assert min(R)>0
eta=sigma*sum(z*x*x for z,x in zip(l,R))
assert eta>F(1,10**12)
print(a,b,eta,len(slacks),min(slacks))
```

Local finite replay:

```python
from fractions import Fraction as F
from itertools import combinations
from random import Random
rng=Random(38)
variance=projection=0
for N in range(2,17):
 for k in range(1,min(N,4)+1):
  for A in combinations(range(N),k):
   ds=[b-a for a,b in combinations(A,2)]
   if len(ds)!=len(set(ds)):continue
   for h in range(1,min(N-1,5)+1):
    X=[sum(j-h+1<=a<=j for a in A) for j in range(N+h-1)]
    mu=F(k*h,N+h-1)
    var=sum((x-mu)**2 for x in X)
    assert var==k*h+2*sum(h-d for d in ds if d<h)-F((k*h)**2,N+h-1)
    ub=k*h+h*(h-1)-F((k*h)**2,N+h-1)
    for s in range(1,h+1):
     l=sum(a<s for a in A);r=sum(a>=N-s for a in A)
     assert (h-s+1)*(max(F(0),l-mu)**2+max(F(0),r-mu)**2)<=var<=ub
     variance+=1
   t=rng.randint(1,4); H=3*t
   p=F(rng.randint(1,4),10); K=[p/t]*t+[(1-2*p)/t]*t+[p/t]*t
   w=F(rng.randint(1,20),10);c=F(rng.randint(1,10),10)
   u=[sum(K[j-a] for a in A if 0<=j-a<H) for j in range(N+H-1)]
   for s in range(1,min(t,N)+1):
    l=sum(a<s for a in A);r=sum(a>=N-s for a in A)
    bound=2*s*max(F(0),c*w-p/t*F(l+r,2))**2
    e=sum((x-c*w)**2 for x in u[:s]+u[-s:])
    assert e>=bound
    projection+=1
assert (variance,projection)==(85008,14163)
print(variance,projection)
```

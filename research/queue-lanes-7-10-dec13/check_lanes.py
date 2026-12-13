#!/usr/bin/env python3
"""Exact controls/falsifiers for queue lanes #7-#10 (Dec 13). No floats in verdicts."""
from fractions import Fraction
from itertools import combinations
from collections import Counter

def check(cond,msg):
    if not cond: raise SystemExit("FAIL: "+msg)

def rank(rows):
    m=[list(map(Fraction,r)) for r in rows]; r=0
    for c in range(len(m[0])):
        piv=next((i for i in range(r,len(m)) if m[i][c]!=0),None)
        if piv is None: continue
        m[r],m[piv]=m[piv],m[r]
        m[r]=[x/m[r][c] for x in m[r]]
        for i in range(len(m)):
            if i!=r and m[i][c]!=0:
                f=m[i][c]; m[i]=[a-f*b for a,b in zip(m[i],m[r])]
        r+=1
    return r

def confluent(exps, roots=(1,-1)):
    rows=[]
    for z in roots:
        rows.append([z**e for e in exps])          # value
        rows.append([e*z**(e-1) for e in exps])    # derivative
    return rows

# #7 two even powers: 4 slots (value+deriv at +-1), rank 2, opposite values unreachable
even=confluent([2,4]); check(rank(even)==2,"rank")
check(even[0]==even[2],"lane control")
mixed=confluent([1,2]); check(mixed[0]!=mixed[2],"mixed")
print("#7 even rank",rank(even),"of 4 rows; value rows identical; mixed control separates")

# #8 ec4b6ec finite two-band witness arithmetic (erdos-460 PowerBandOwnerStars.md)
n,b=137566,17
check(n-64715==263*277 and n-66293==263*271 and (n-b)%263==0,"lane control")
charge=sum(Fraction(b,d) for d in (64715,66293)); check(charge<1,"charge")
print("#8 witness verified; single-star charge b*sum(1/d)=",charge,"<1 (aggregate flip still open)")

# #9 lag-filled non-Sidon control: pooled band counts unchanged, anchored J must reject
def lags(S): return Counter(y-x for x,y in combinations(sorted(S),2))
def bands(S,W=6):
    c=Counter()
    for d,k in lags(S).items(): c[(d-1)//W]+=k
    return c
def J(S,anchors,W):
    return sum((lambda t:t*(t-1)//2)(sum(1 for a in S if s<=a<=s+W)) for s in anchors)
A=(0,1,4,10,12,17); B=(0,1,5,8,13,17)
check(max(lags(A).values())==1,"lane control")
check(max(lags(B).values())==2,"lane control")
check(bands(A)==bands(B),"lane control")
check(J(A,[0,13],4)==3 and J(B,[0,13],4)==2,"lane control")
print("#9 pooled bands equal",dict(bands(A)),"J: Sidon 3 vs non-Sidon control 2 -> statistic survives control")

# #10 maximum != maximal: star K1,3 hitting numbers differ; rounding target must be maximum
verts=[0,1,2,3]; edges={(0,i) for i in (1,2,3)}
def indep(S): return all(not({x,y}<=set(S)) for x,y in edges)
allind=[S for r in range(5) for S in combinations(verts,r) if indep(S)]
alpha=max(len(S) for S in allind)
maximum=[S for S in allind if len(S)==alpha]
maximal=[S for S in allind if all(not indep(tuple(sorted(S+(v,)))) for v in verts if v not in S)]
def hitting(fam):
    for r in range(5):
        for T in combinations(verts,r):
            if all(set(T)&set(S) for S in fam): return r
check(alpha==3 and hitting(maximum)==1 and hitting(maximal)==2,"lane control")
print("#10 K1,3: h(maximum)=1 < h(maximal)=2 -> maximal-rounding is the wrong (stronger) target")
print("ALL LANES PASS")

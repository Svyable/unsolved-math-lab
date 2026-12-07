"""LB-008 exact finite certificate: requires only lb_exact.py, Python 3.10+.
Run without -O. Geometric identification and independent review are separate.
"""
from lb_exact import *
from collections import Counter
H={0,21,42,63,64,85,106,127}
par=lambda x:x.bit_count()%2
reps=lambda S:sorted({min(x^s for s in S) for x in range(128)})
q=lambda x:min(x^h for h in H)
assert all(not par(h&15) for h in H)
stabs=Counter()
for I in tet:
    st=span(colors[i] for i in I)&H;stabs[len(st)]+=1
    assert len(st)<=2
    if len(st)==2:
        h=next(h for h in st if h)
        assert sum(colors[a]^colors[b]==h for a,b in combinations(I,2))==1
assert stabs=={1:100,2:500}
E=[]; emap={}
for i,c in enumerate(colors):
    for x in reps(span([c,*H])):
        j=len(E);E.append((i,x))
        for h in H:emap[i,x^h]=(j,1);emap[i,x^c^h]=(j,-1)
branch={};nbranches=0
for a,b in edges:
    if colors[a]^colors[b] not in H:continue
    S=span([colors[a],colors[b]]+[colors[j] for j in adj[a]&adj[b]])
    n=next(m for m in range(128) if par(m&colors[a]) and par(m&colors[b]) and all(not par(m&colors[j]) for j in adj[a]&adj[b]))
    assert all(not par(n&h) for h in H&S)
    assert len(S)==16*len(H&S) # genus two in quotient
    J={}
    for y in reps(span([*S,*H])):
        j=nbranches;nbranches+=1
        for h in H:
            for s in S:
                x=y^h^s;val=(j,(-1)**par(n&s))
                assert x not in J or J[x]==val
                J[x]=val
    branch[a,b]=J
assert nbranches==100
C=[];nb=0
for a,b in edges:
    S=span([colors[a],colors[b],*H]);branched=(a,b) in branch
    for x in reps(S):
        r=Counter()
        for i,y,s in [(b,x^colors[a],1),(b,x,-1),(a,x^colors[b],-1),(a,x,1)]:
            j,t=emap[i,y];r[j]+=s*t
        if branched:
            assert all(v%2==0 for v in r.values());r=Counter({j:v//2 for j,v in r.items()});nb+=1
        boundary=Counter()
        for j,v in r.items():
            i,y=E[j];boundary[q(y^colors[i])]+=v;boundary[q(y)]-=v
        assert not any(boundary.values())
        if branched:
            j,s=branch[a,b][x];r[len(E)+j]=s
        C.append({j:v for j,v in r.items() if v})
assert (len(E),len(C),nb)==(960,3280,800)
counts=[16,len(E),len(C)]+[sum(128//len(span([*(colors[i] for i in I),*H])) for I in faces) for faces in (tri,tet)]
assert counts==[16,960,3280,3400,1100]
assert sum((-1)**i*n for i,n in enumerate(counts))==36
plus=[14,66,126,178,234,282,338,386,442,486,926,967,1014,1051,1086,1119,1158,1191,1230,1259,1634,1662,1698,1726,1738,1770,1806,1834,1874,1898,2130,2183,2238,2291,2346,2395,2454,2507,2562,2607]
minus=[26,78,138,190,246,294,350,398,454,498,554,598,622,658,702,738,782,818,862,898,954,991,1002,1035,1074,1107,1146,1179,1218,1251,1302,1335,1370,1399,1434,1463,1482,1519,1554,1583,2142,2195,2250,2303,2358,2407,2466,2519,2574,2619,2854,2866,2886,2898,2918,2934,2946,2958,2978,2990]
z={**dict.fromkeys(plus,1),**dict.fromkeys(minus,-1)}
assert len(z)==100
def apply(z):
    r=Counter()
    for i,s in z.items():
        for j,v in C[i].items():r[j]+=s*v
    return {j:v for j,v in r.items() if v}
out=apply(z);assert set(out)==set(range(len(E),len(E)+100)) and all(abs(v)==1 for v in out.values())
mutant=z.copy();mutant[min(z)]*=-1;assert apply(mutant)!=out
mask=int("f000f000f000f000f000963c963c963c963c963cf000f000f000f000f000f000f000f000f000963c963c963c963c963c963c963c963c963c963c963c963c963c963c963c963cf000f000f000f000f000963c963c963c963c963c963c963c963c963c963cf000f000f000f000f000f000f000f000f000",16)
ordinary=[r for r in C if all(j<len(E) for j in r)]
def failures(mask):return sum(sum(v*((mask>>j)&1) for j,v in r.items())%2!=1 for r in ordinary)
assert len(ordinary)==2480 and failures(mask)==0
assert failures(mask^(1<<next(iter(ordinary[0]))))>0
# Exact branch-cochain relations, from characters on the quotient.
from fractions import Fraction
rows=[]
for ch in range(128):
    if any(par(ch&h) for h in H):continue
    vs={i for i,c in enumerate(colors) if par(ch&c)}
    es=[(a,b) for a,b in edges if a in vs and b in vs]
    selected={e for e in es if e in branch and not adj[e[0]]&adj[e[1]]&vs}
    gs={i:set() for i in vs}
    for a,b in es:
        if (a,b) not in selected:gs[a].add(b);gs[b].add(a)
    rem=set(vs);comp={}
    while rem:
        a=min(rem);rem.remove(a);todo=[a];comp[a]=a
        while todo:
            i=todo.pop();ns=gs[i]&rem;rem-=ns;todo.extend(ns)
            for j in ns:comp[j]=a
    for root in sorted(set(comp.values())):
        pot=[-(-1)**par(ch&x) if comp.get(i)==root else 0 for i,x in E]
        row=[None]*100
        for r in C:
            val=sum(v*pot[j] for j,v in r.items() if j<len(E))
            br=[(j-len(E),v) for j,v in r.items() if j>=len(E)]
            if not br:assert val==0;continue
            j,s=br[0];val*=s
            assert row[j] is None or row[j]==val
            row[j]=val
        assert all(x is not None for x in row)
        if any(row):rows.append(row)
basis={}
for rr in rows:
    a={i:Fraction(v) for i,v in enumerate(rr) if v}
    while a:
        i=min(a);x=a[i]
        if i not in basis:basis[i]={j:v/x for j,v in a.items()};break
        for j,v in basis[i].items():
            a[j]=a.get(j,0)-x*v
            if not a[j]:a.pop(j)
assert len(rows)==100 and len(basis)==96
from itertools import product
free=sorted(set(range(100))-set(basis));count=0
for t in product([-1,1],repeat=4):
    d=dict(zip(free,t))
    for i,a in sorted(basis.items(),reverse=True):d[i]=-sum(v*d[j] for j,v in a.items() if j!=i)
    if all(v in (-1,1) for v in d.values()):count+=1
assert count==16
print("LB-008: integral cycle, spin mask, 96 independent relations, 16 sign patterns; exact finite checks passed.")

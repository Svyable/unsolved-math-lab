"""Exact Seifert diagram certificates for LB-008; run without -O.
Finite check only. See LB008-SPHERE-OBSTRUCTION.md for geometric bridge.
"""
from lb008_certificate import *
from lb_exact import v as coords
from fractions import Fraction as F
from functools import cmp_to_key
def sub(x,y):return add(x,neg(y))
def scale(x,n):return (x[0]*n,x[1]*n)
def div(x,y):
    a,b=y;N=a*a+a*b-b*b;assert N
    return scale(prod(x,(a+b,-b)),F(1,N))
def sgn(x):
    a,b=x;u=2*a+b
    if not b:return (u>0)-(u<0)
    if not u:return (b>0)-(b<0)
    if (u>0)==(b>0):return 1 if b>0 else -1
    q=u*u-5*b*b;assert q
    return (1 if u>0 else -1) if q>0 else (1 if b>0 else -1)
def dot(x,y):return sm(prod(a,b) for a,b in zip(x,y))
def det2(a,b):return sub(prod(a[0],b[1]),prod(a[1],b[0]))
def vsub(a,b):return tuple(sub(x,y) for x,y in zip(a,b))
def interp(a,b,t):return tuple(add(x,prod(t,sub(y,x))) for x,y in zip(a,b))
face_data=[(a,b,x) for a,b in edges for x in reps(span([colors[a],colors[b],*H]))]
assert len(face_data)==len(C)
byedge={}
for i in z:
    for j in C[i]:
        if j<len(E):byedge.setdefault(j,[]).append(i)
assert all(len(v)==2 for v in byedge.values())
rem=set(z);components=[]
while rem:
    i=min(rem);rem.remove(i);todo=[i];comp={i}
    while todo:
        k=todo.pop()
        for j in C[k]:
            if j>=len(E):continue
            for l in byedge[j]:
                if l in rem:rem.remove(l);todo.append(l);comp.add(l)
    components.append(comp)
assert len(components)==4 and all(len(c)==25 for c in components)
faces=[(I,tuple(sm(coords[i][j] for i in I) for j in range(4))) for I in tet]
def project(seq):
    I,n=next((I,n) for I,n in faces if not set(I)&set(seq));D=dot(n,coords[I[0]])
    assert all(dot(n,coords[i])==D for i in I)
    c=tuple(scale(x,F(101,400)) for x in n)
    assert sgn(sub(dot(n,c),D))==1
    for J,m in faces:
        if J!=I:assert sgn(sub(dot(m,c),dot(m,coords[J[0]])))==-1
    drop=next(i for i,x in enumerate(n) if x!=Z)
    xyz=[]
    for i in seq:
        p=coords[i];t=div(sub(D,dot(n,c)),sub(dot(n,p),dot(n,c)))
        assert sgn(t)>0 and sgn(sub(O,t))>=0
        y=interp(c,p,t);assert dot(n,y)==D
        xyz.append(tuple(x for j,x in enumerate(y) if j!=drop))
    return xyz
def diagram(xyz,k):
    pts=[(add(a,scale(d,k)),add(b,scale(d,k*k+1)),d) for a,b,d in xyz]
    N=len(pts);events=[]
    for i,j in combinations(range(N),2):
        if j==i+1 or (i==0 and j==N-1):continue
        a,b=pts[i],pts[(i+1)%N];c,d=pts[j],pts[(j+1)%N]
        u,w=vsub(b,a),vsub(d,c);r=vsub(c,a);den=det2(u,w)
        if den==Z:
            if det2(r,u)==Z:return None
            continue
        t=div(det2(r,w),den);s=div(det2(r,u),den)
        if any(sgn(x)<0 or sgn(sub(O,x))<0 for x in (t,s)):continue
        if any(x in (Z,O) for x in (t,s)):return None
        assert sub(interp(a,b,t)[2],interp(c,d,s)[2])!=Z
        events.append(((i,t),(j,s)))
    for i in range(N):
        a,b,c=pts[i-1],pts[i],pts[(i+1)%N]
        if det2(vsub(b,a),vsub(c,b))==Z:return None
    ev=[x for cr in events for x in cr]
    if len(set(ev))!=len(ev):return None
    def cmp(a,b):
        return (a[0]>b[0])-(a[0]<b[0]) if a[0]!=b[0] else sgn(sub(a[1],b[1]))
    ev.sort(key=cmp_to_key(cmp));m=len(events)
    if not m:return (0,1,0)
    partner={}
    for a,b in events:
        i,j=ev.index(a),ev.index(b);partner[i]=j;partner[j]=i
    rem=set(range(2*m));s=0
    while rem:
        i=min(rem);s+=1
        while i in rem:
            rem.remove(i);i=(partner[i]+1)%(2*m)
    assert (1+m-s)%2==0
    return m,s,(1+m-s)//2
expected=[(4,3,1),(4,3,1),(2,3,0),(1,2,0)]
groups=[{0,42,64,106},{0,21,64,85}]
for j,comp in enumerate(components):
    g={};poles=set();evals=Counter()
    for i in comp:
        a,b,x=face_data[i]
        poles|={q(x),q(x^colors[a])}
        g.setdefault(a,set()).add(b);g.setdefault(b,set()).add(a)
        for l,val in C[i].items():evals[l]+=z[i]*val
    assert len(poles)==2 and all(len(n)==2 for n in g.values())
    assert not any(v for l,v in evals.items() if l<len(E))
    support={l-len(E):v for l,v in evals.items() if l>=len(E) and v}
    assert len(support)==25 and all(abs(v)==1 for v in support.values())
    a=min(g);seq=[a];b=min(g[a])
    while b!=a:
        seq.append(b);b=next(iter(g[b]-{seq[-2]}))
    assert len(seq)==len(g)==25
    r=diagram(project(seq),[1,2,2,2][j]);assert r==expected[j]
    p0,p1=sorted(poles);h=p0^p1
    assert par(h&15)==1
    assert all(h^colors[face_data[i][0]] in H for i in comp)
    isotropy=Counter(colors[face_data[i][0]]^colors[face_data[i][1]] for i in comp)
    assert set(isotropy)==groups[j%2]-{0}
    assert sorted(isotropy.values())==[5,5,15]
    print(j,sorted(poles),h,r,dict(isotropy))
def cc(vs):
    rem=set(vs);n=0
    while rem:
        n+=1;todo=[rem.pop()]
        while todo:
            ns=adj[todo.pop()]&rem;rem-=ns;todo.extend(ns)
    return n
for G in groups:
    counts=[128//len(G)]+[sum(128//len(span([*(colors[i] for i in I),*G])) for I in fs) for fs in ([(i,) for i in range(120)],edges,tri,tet)]
    chi=sum((-1)**i*n for i,n in enumerate(counts))
    b1=sum(max(0,cc(i for i,c in enumerate(colors) if par(ch&c))-1) for ch in range(128) if all(not par(ch&g) for g in G))
    assert (chi,b1,chi-2+2*b1)==(112,35,180)
print("Two disk-fillable pole links, two square-zero sphere candidates, and two intermediate quotient checks passed.")

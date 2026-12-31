"""Exact LB-007 certificate. Run with Python 3.10+, without -O."""
from lb007_color_model import *
from collections import deque
from fractions import Fraction as F

H={0,63,64,127}
par=lambda x:x.bit_count()%2
q=lambda x:min(x^h for h in H)
assert {63,127}<=free
assert all(span([k]) & H == {0} for k in colors)
for a,b in edges:
    C=span([colors[a],colors[b]])
    assert (C & H) == ({0,64} if colors[a]^colors[b]==64 else {0})
active={27:[0,10,21,2,51,40],30:[1,11,22,32,116,20],39:[1,11,22,3,52,41],45:[0,10,21,31,115,29]}
extra=[[23,[[[0,10,21,2,12,51,40],[-3,3],[-3,-3]],[[0,10,59,48,8,18,29],[-3,0],[-3,-3]],[[2,12,23,4,14,53,42],[-3,-3],[-3,-3]],[[4,14,25,6,16,55,44],[-3,-1],[-3,-3]],[[6,16,27,8,18,57,46],[-1,-1],[-3,-3]]],[41,92,62,61,80,11,78,77,116,105,104]],[29,[[[60,70,81,62,72,111,100],[-3,-3],[-3,-3]],[[60,70,119,108,68,78,89],[-3,-3],[-3,-3]],[[62,72,83,64,74,113,102],[-3,0],[-3,-3]],[[64,74,85,66,76,115,104],[-3,-3],[-3,-3]],[[66,76,87,68,78,117,106],[-3,-3],[-3,-3]]],[5,4,3,2,1,0,9,8,7,6]],[43,[[[1,11,22,3,13,52,41],[-3,-3],[-3,-3]],[[1,11,50,49,9,19,20],[-3,-3],[-3,-3]],[[3,13,24,5,15,54,43],[-3,-3],[-3,-3]],[[5,15,26,7,17,56,45],[-3,-1],[-3,-3]],[[7,17,28,9,19,58,47],[-3,0],[-3,-3]]],[40,91,61,60,89,10,77,76,115,104,103]],[46,[[[61,71,82,63,73,112,101],[-3,-1],[-3,-3]],[[61,71,110,109,69,79,80],[-3,-3],[-3,-3]],[[63,73,84,65,75,114,103],[-3,-3],[-3,-3]],[[65,75,86,67,77,116,105],[-3,-3],[-3,-3]],[[67,77,88,69,79,118,107],[-3,-3],[-3,-3]]],[5,4,3,2,1,0,9,8,7,6]]]
def sub(x,y): return add(x,neg(y))
def scale(x,k): return tuple(a*k for a in x)
def div(x,y):
    a,b=y; norm=a*a+a*b-b*b; assert norm
    return scale(prod(x,(a+b,-b)),F(1,norm))
def sgn(x):
    a,b=x; u=2*a+b
    if not b: return (u>0)-(u<0)
    if not u: return 1 if b>0 else -1
    if (u>0)==(b>0): return 1 if b>0 else -1
    d=u*u-5*b*b; assert d
    return (1 if u>0 else -1) if d>0 else (1 if b>0 else -1)
def dot(x,y): return sm(prod(a,b) for a,b in zip(x,y))
def det(x,y): return sub(prod(x[0],y[1]),prod(x[1],y[0]))
def diff(x,y): return tuple(sub(a,b) for a,b in zip(x,y))
faces=[(I,tuple(sm(v[i][j] for i in I) for j in range(4))) for I in sorted(tet)]
def project(paths,uv):
    used=set().union(*map(set,paths))
    I,n=next((I,n) for I,n in faces if not used.intersection(I))
    D=dot(n,v[I[0]])
    assert all(dot(n,v[i])==D for i in I)
    C=tuple(scale(x,F(101,400)) for x in n)
    assert sgn(sub(dot(n,C),D))>0
    for J,m in faces:
        if I!=J: assert sgn(sub(dot(m,C),dot(m,v[J[0]])))<0
    drop=next(j for j,x in enumerate(n) if x!=Z)
    def one(i):
        t=div(sub(D,dot(n,C)),sub(dot(n,v[i]),dot(n,C)))
        assert sgn(t)>0 and sgn(sub(O,t))>=0
        Y=tuple(add(c,prod(t,sub(x,c))) for x,c in zip(v[i],C))
        assert dot(n,Y)==D
        a,b,c=(x for j,x in enumerate(Y) if j!=drop)
        return add(a,scale(c,uv[0])),add(b,scale(c,uv[1])),c
    return [[one(i) for i in path] for path in paths]
def crossing(a,b,c,d):
    u,w,r=diff(b,a),diff(d,c),diff(c,a)
    D=det(u,w)
    if D==Z:
        assert det(r,u)!=Z
        return 0
    x,y=div(det(r,w),D),div(det(r,u),D)
    bounds=(sgn(x),sgn(sub(O,x)),sgn(y),sgn(sub(O,y)))
    if min(bounds)<0:return 0
    assert min(bounds)>0
    z=sub(add(a[2],prod(x,u[2])),add(c[2],prod(y,w[2])))
    assert z!=Z
    return sgn(D)*sgn(z)
def pedges(p): return list(zip(p,p[1:]+p[:1]))
def unknotted(p,uv):
    A,=project([p],uv)
    n=len(A)
    assert len({x[:2] for x in A})==n
    assert all(det(diff(A[i],A[i-1]),diff(A[(i+1)%n],A[i]))!=Z for i in range(n))
    for i,j in combinations(range(n),2):
        if j-i in (1,n-1):continue
        assert crossing(A[i],A[(i+1)%n],A[j],A[(j+1)%n])==0
def zero_linking(p,z,uv):
    assert not set(p)&set(z)
    P,Q=project([p,z],uv)
    assert sum(crossing(a,b,c,d) for a,b in pedges(P) for c,d in pedges(Q))==0
def reduce(a,basis):
    a=dict(a)
    while a:
        i=min(a);w=a[i]
        if i not in basis:break
        for j,z in basis[i].items():
            a[j]=a.get(j,0)-w*z
            if not a[j]:del a[j]
    return a
def insert(v,B):
    a=reduce(v,B)
    if not a:return False
    i=min(a);B[i]={j:w/a[i] for j,w in a.items()}
    return True
def chain(p):return {tuple(sorted((a,b))):F(1 if a<b else -1) for a,b in pedges(p)}
def nerve(c):
    vs={i for i in range(120) if par(c&colors[i])}
    es=[(a,b) for a,b in edges if {a,b}<=vs]
    B={}
    for a,b,d in tri:
        if {a,b,d}<=vs:insert({(a,b):F(1),(b,d):F(1),(a,d):F(-1)},B)
    return vs,es,B
def comp(vs,es):
    ed=[set() for _ in range(120)]
    for a,b in es:ed[a].add(b);ed[b].add(a)
    rem=set(vs);cc=0
    while rem:
        cc+=1;q0=[rem.pop()]
        for a in q0:
            for b in ed[a]&rem:rem.remove(b);q0.append(b)
    return cc
def dim(vs,es,B):return len(es)-len(vs)+comp(vs,es)-len(B)
def certify_torus(p,uv,c):
    assert len(set(p))==len(p)
    assert all(b in adj[a] for a,b in pedges(p))
    assert all(par(c&colors[i]) for i in p)
    assert all(not par(c&h) for h in H)
    assert sum(q(colors[a])!=q(colors[b]) for a,b in pedges(p))==4
    for slope in [uv]+[(a,b) for a in range(-3,4) for b in range(-3,4)]:
        try:
            unknotted(p,slope)
            return
        except AssertionError:
            pass
    raise AssertionError(('no crossing-free diagram',p))
chars=[c for c in range(128) if all(not par(c&h) for h in H)]
marks={c:set() for c in chars}
component_count=0;types=Counter()
for a,b in edges:
    if colors[a]^colors[b]!=64:continue
    C=[colors[a],colors[b]]; E=[colors[i] for i in adj[a]&adj[b]]
    assert len(E)==5
    B=span([*H,*C]);D=span([*H,*C,*E]);n=128//len(D)
    cs=[c for c in chars if all(not par(c&k) for k in C) and all(par(c&k) for k in E)]
    assert len(cs) in (1,2)
    for c in cs:marks[c].add((a,b))
    types[(n,len(cs))]+=n;component_count+=n
assert component_count==100 and types=={(1,1):20,(2,2):80}
assert {c for c in chars if marks[c]}==set(active)|{c for c,_,_ in extra}
for c,p in active.items():
    certify_torus(p,(1,2),c)
    vs,es,B=nerve(c)
    assert dim(vs,es,B)==1 and reduce(chain(p),B)
for c,rows,z in extra:
    vs,es,B=nerve(c)
    assert dim(vs,es,B)==6
    D=dict(B)
    for p,plane,linkplane in rows:
        certify_torus(p,plane,c)
        assert insert(chain(p),D)
        zero_linking(p,z,linkplane)
    d=c^15
    vs,es,B=nerve(d)
    assert dim(vs,es,B)==6 and set(z)<=vs and reduce(chain(z),B)
    mark=marks[c]
    es0=[e for e in es if e not in mark]
    assert len(mark)==10 and set(mark)<=set(es)
    assert len(set(z))==len(z) and set(chain(z))<=set(es0)
    assert all(not set(b).intersection(mark) for b in B.values())
    assert dim(vs,es0,B)==1
    print(f'character {c}: five independent unknotted torus directions; same annihilator as branch classes')
print('24 independent torus directions span all 100 branch components over the rationals')


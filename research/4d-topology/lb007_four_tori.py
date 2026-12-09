"""LB-007 four-torus obstruction: exact finite certificate only.
Python 3.10+, no dependencies; run without -O. See accompanying proof note.
"""
from lb_exact import *
from fractions import Fraction as F
H={0,63,64,127}
par=lambda x:x.bit_count()%2
q=lambda x:min(x^h for h in H)
chars=[c for c in range(128) if all(not par(c&h) for h in H)]
Tori={27:[0,10,21,2,51,40],30:[1,11,22,32,116,20],39:[1,11,22,3,52,41],45:[0,10,21,31,115,29]}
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
 w=u*u-5*b*b;assert w
 return (1 if u>0 else -1) if w>0 else (1 if b>0 else -1)
def dot(x,y):return sm(prod(a,b) for a,b in zip(x,y))
def det2(a,b):return sub(prod(a[0],b[1]),prod(a[1],b[0]))
def vsub(a,b):return tuple(sub(x,y) for x,y in zip(a,b))
def interp(a,b,t):return tuple(add(x,prod(t,sub(y,x))) for x,y in zip(a,b))
faces=[(I,tuple(sm(v[i][j] for i in I) for j in range(4))) for I in tet]
def planar(p):
 I,n=next((I,n) for I,n in faces if not set(I)&set(p));D=dot(n,v[I[0]])
 assert all(dot(n,v[i])==D for i in I)
 c=tuple(scale(x,F(101,400)) for x in n)
 assert sgn(sub(dot(n,c),D))==1
 for J,m in faces:
  if J!=I:assert sgn(sub(dot(m,c),dot(m,v[J[0]])))==-1
 drop=next(i for i,x in enumerate(n) if x!=Z);pts=[]
 for i in p:
  t=div(sub(D,dot(n,c)),sub(dot(n,v[i]),dot(n,c)))
  assert sgn(t)>0 and sgn(sub(O,t))>=0
  y=interp(c,v[i],t);assert dot(n,y)==D
  a,b,d=(x for j,x in enumerate(y) if j!=drop)
  pts.append((add(a,d),add(b,scale(d,2))))
 N=len(pts);assert len(set(pts))==N
 for i in range(N):
  a,b,c=pts[i-1],pts[i],pts[(i+1)%N]
  assert det2(vsub(b,a),vsub(c,b))!=Z
 for i,j in combinations(range(N),2):
  if j==i+1 or (i==0 and j==N-1):continue
  a,b=pts[i],pts[(i+1)%N];c,d=pts[j],pts[(j+1)%N]
  u,w=vsub(b,a),vsub(d,c);r=vsub(c,a);den=det2(u,w)
  if den==Z:assert det2(r,u)!=Z;continue
  t=div(det2(r,w),den);s=div(det2(r,u),den)
  assert any(sgn(x)<0 or sgn(sub(O,x))<0 for x in (t,s))
def reduce(a,basis):
 a=dict(a)
 while a:
  i=min(a);w=a[i]
  if i not in basis:break
  for j,z in basis[i].items():
   a[j]=a.get(j,0)-w*z
   if not a[j]:del a[j]
 return a
for ch,p in Tori.items():
 assert ch in chars and len(set(p))==6
 assert all(b in adj[a] for a,b in zip(p,p[1:]+p[:1]))
 assert sum(q(colors[a])!=q(colors[b]) for a,b in zip(p,p[1:]+p[:1]))==4
 planar(p)
 vs={i for i,c in enumerate(colors) if par(ch&c)};assert set(p)<=vs
 es=[(a,b) for a,b in edges if a in vs and b in vs];rem=set(vs);cc=0
 while rem:
  cc+=1;todo=[rem.pop()]
  while todo:
   ns=adj[todo.pop()]&rem;rem-=ns;todo.extend(ns)
 B={}
 for a,b,c in tri:
  if not {a,b,c}<=vs:continue
  r=reduce({(a,b):F(1),(b,c):F(1),(a,c):F(-1)},B)
  if r:B[min(r)]={i:w/r[min(r)] for i,w in r.items()}
 assert len(es)-len(vs)+cc-len(B)==1
 z={tuple(sorted((a,b))):F(1 if a<b else -1) for a,b in zip(p,p[1:]+p[:1])}
 assert reduce(z,B)
 print('character',ch,'dimension 1; polygon nonzero; crossing-free diagram')
forced=[]
for a,b in edges:
 if q(colors[a])!=q(colors[b]):continue
 S=span([colors[a],colors[b]]+[colors[j] for j in adj[a]&adj[b]])
 if span([*S,*H])!=set(range(128)):continue
 n=next(m for m in range(128) if par(m&colors[a]) and par(m&colors[b]) and all(not par(m&colors[j]) for j in adj[a]&adj[b]))
 support=[ch for ch in chars if all(not par((ch^n)&s) for s in S)]
 if len(support)==1 and support[0]^15 in Tori:
  forced.append((a,b,support[0]^15,1+len(S)//32))
assert len(forced)==20 and all(g==3 for a,b,c,g in forced)
assert {(a,b) for a,b,c,g in forced}=={(a,a+10) for a in [*range(20,30),*range(80,90)]}
print('20 genus-three branch components; character support covered:',forced)

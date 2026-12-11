from collections import Counter
from random import Random
from itertools import combinations
from math import comb
DSETS={2:[0,1,3],3:[0,1,3,9],4:[0,1,4,14,16],5:[0,1,3,8,12,18],7:[0,1,3,13,32,36,43,52]}
rng=Random(12345); counts=Counter()
def arc(t,h,v):return {(t+i)%v for i in range(h)}
def J(w,v):return arc(-w,2*w,v)
def sidon(A):
 ds=[b-a for a,b in combinations(sorted(A),2)];return len(ds)==len(set(ds))
def circ(x,y,v):return min((x-y)%v,(y-x)%v)
for q,D in DSETS.items():
 v=q*q+q+1;K=q+1;D=set(D)
 assert Counter((x-y)%v for x in D for y in D if x!=y)==Counter(range(1,v))
 for h in range(1,v+1):
  X=[len(D&arc(t,h,v)) for t in range(v)]
  assert sum((v*x-K*h)**2 for x in X)==v*q*h*(v-h)
  counts['variance']+=1
  for s in range(1,h+1):
   for t in range(v):
    m=len(D&arc(t,s,v)); a=max(0,v*m-K*h)
    assert (h-s+1)*a*a<=v*q*h*(v-h)
    counts['single cluster']+=1
  for _ in range(50):
   s1=rng.randint(1,h);s2=rng.randint(1,h)
   U=D&arc(rng.randrange(v),s1,v); V=(D&arc(rng.randrange(v),s2,v))-U
   a,b=len(U),len(V)
   assert v*((h-s1+1)*a*a+(h-s2+1)*b*b)<=q*h*(v-h)+2*K*h*h*(a+b)
   counts['joint cluster']+=1
 for c in range(v):
  Dc={(x-c)%v for x in D}
  if q<=3:
   As=[{i for i in range(v) if mask>>i&1} for mask in range(1<<v)]
  else:
   As=[]
   for _ in range(60):
    A={x for x in Dc if rng.randrange(3)}; pool=list(set(range(v))-A);rng.shuffle(pool)
    for x in pool:
     if sidon(A|{x}):A.add(x)
    As.append(A)
  for A in As:
   if not sidon(A):continue
   for w in range(1,v//6+1):
    left=len(A&set(range(w)));right=len(A&set(range(v-w,v)))
    far=(Dc-A)-J(2*w,v)
    assert comb(left,2)+comb(right,2)<=comb(len(Dc&J(3*w,v)),2)+sum(sum(0<circ(x,y,v)<=w for y in Dc) for x in far)
    counts['cut/edit']+=1
print(dict(counts))

import itertools
from fractions import Fraction as F
N=12
families=[
 ([(F(1),[F(1,2)]*2)], [[F(1)]*(N+1)]),
 ([(F(1,3),[F(1,4), F(1,2), F(1,4)]),
   (F(2,3),[F(1,2), F(0), F(1,2)])],
  [[F(2)]+[F(1)]*(N+1), [F(1)]*(N+1)+[F(3,2)]]),
]
tested=0
for flags in itertools.product((0,1),repeat=N):
 A=[i for i,v in enumerate(flags) if v]; k=len(A)
 ds=[a-b for a in A for b in A if a>b]
 if len(set(ds))!=len(ds):continue
 for rs,qs in families:
  H=len(rs[0][1]); J=range(N+H-1)
  dot=lambda u,v:sum(l*sum(x*y for x,y in zip(ur,vr)) for (l,_),ur,vr in zip(rs,u,v))
  us=[[sum(K[j-a] for a in A if 0<=j-a<H) for j in J] for l,K in rs]
  C=lambda d:sum(l*sum(K[j]*K[j+d] for j in range(H-d)) for l,K in rs)
  S=1+(k-1)*C(0); D=sum(C(d) for d in range(1,H) if d not in ds)
  assert all(sum(l*sum(K[j]*Q[x+j] for j in range(H)) for (l,K),Q in zip(rs,qs))>=1 for x in range(N))
  P=dot(qs,us); M=dot(qs,qs)
  vs=[[u-P/M*q for u,q in zip(ur,qr)] for ur,qr in zip(us,qs)]
  V=dot(vs,vs)
  assert M*S-k*k==2*M*D+M*V+(P-k)*(P+k)
  assert min(D,V,P-k)>=0
  tested+=1
print(tested,"exact Sidon set / kernel ledger checks")

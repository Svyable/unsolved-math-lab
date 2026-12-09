"""Independent arithmetic replay of middle-strip.mjs, pinned at
ee50627061ed06b10b418de040cbf4e5cf50913b. No floating point.
This checks only the middle-strip certificate, not the analytic reductions.
Run python3 independent-middle-strip.py (Python standard library only).
"""
from math import isqrt, prod
from functools import lru_cache
from fractions import Fraction as F
Q=2**38; R=10000; B=3*2**18; J=1280
cd=lambda a,b:-(-a//b)
def rt(a):
 z=isqrt(a*Q);return z+(z*z!=a*Q)
def mul(a,b):return cd(a*b,Q)
def pw(a,e):
 if e==0:return Q
 if e==1:return a
 b=pw(a,e//2);c=mul(b,b)
 return mul(c,a) if e%2 else c
def factor(n):
 P=prod(range(4,n+1,2));D=prod(range(3,n,2))
 return F(n*(n+2)*64*P**4*106**2,n**4*D**4*333**2)
assert 355*564189**2<113*10**12
@lru_cache(None)
def h(m,l):
 r=7;e=l
 while r and e%2==0:r-=1;e//=2
 s=Q;d=B*2048
 for j in range(1,J+1):
  t=j*j;a=rt(cd(Q*d,d+t*m));b=cd(Q*d*l,d*l+t*(B-m)*64)
  for _ in range(r):b=rt(b)
  v=Q-mul(a,pw(b,e));assert v>=0
  s+=(1 if j==J else 2)*(4096*v//t)
 # mesh^2 * 4/8 = 1/8192; subtract an upward-rounded error.
 return (s//128+v//20-cd(Q,8192))*564189//10**6
def w(beta,z):
 lo=0;hi=R+1
 while hi-lo>1:
  mid=(lo+hi)//2
  if mid*(R+2*mid)**2*beta.denominator<=z*beta.numerator*R*R:lo=mid
  else:hi=mid
 return lo
def probe(ml,mr,ql):
 m=F(ml+mr,2*B);q=F(ql,B);beta=m,(1-m)*q;dust=1-sum(beta);lo=R;hi=9*R
 while hi-lo>1:
  z=(lo+hi)//2;a,b=(w(t,z) for t in beta)
  if a+b+z*dust>R:hi=z
  else:lo=z
 a,b=(w(t,lo) for t in beta);return a,min(b,R-a)
def accept(ml,mr,ql,qr,C,margin):
 l=min(65536,64*B*B//(qr*qr)) if qr else 65536
 good=min(h(ml,l),h(mr,l));assert good>0
 a,b=probe(ml,mr,ql);assert a>=0 and b>=0 and a+b<=R
 x,y=F(a,R),F(b,R);q=F(ql,B)
 def val(i):
  m=F(i,B);return m/(1+2*x)+(1-m)*q/(1+2*y)+(1-m)*(1-q)
 return C*(1+2*x*x+2*y*y)*max(val(ml),val(mr))**2*margin**4 < F(good,Q)**4
def run(n,qmin,margin):
 C=factor(n);h.cache_clear()
 stack=[(B//4,4*B//5+1,qmin,B,0)];done=pruned=splits=depth=0
 while stack:
  ml,mr,ql,qr,d=stack.pop()
  if ql*ql*(B-mr)>mr*B*B:pruned+=1;continue
  if accept(ml,mr,ql,qr,C,margin):done+=1;depth=max(depth,d);continue
  assert d<24,(ml,mr,ql,qr,d)
  splits+=1
  if mr-ml>=qr-ql:
   c=(ml+mr)//2;stack.extend([(c,mr,ql,qr,d+1),(ml,c,ql,qr,d+1)])
  else:
   c=(ql+qr)//2;stack.extend([(ml,mr,c,qr,d+1),(ml,mr,ql,c,d+1)])
 assert splits+1==done+pruned
 print(dict(dimension_floor=n,accepted=done,pruned=pruned,splits=splits,depth=depth,cache=h.cache_info().currsize,unresolved=0))
if __name__=="__main__":
 run(37,0,F(5001,5000))
 run(33,B//6,F(5001,5000))

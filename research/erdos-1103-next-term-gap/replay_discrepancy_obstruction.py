from fractions import Fraction
from math import isqrt, prod, pi, sin
from cmath import exp


def primes(n):
    return [p for p in range(2, n+1) if all(p%d for d in range(2,isqrt(p)+1))]


def compatible(R,q,k):
    return 0 not in R and 0 < len(R) <= k and not R.intersection({-r%q for r in R})


# Finite prefix of the resonance construction. Exact integer counts;
# floating point is used only to check the Fourier coefficient identity.
k=24
ps=[3,5,7]
W=4*prod(p*p for p in ps)
R={p:{pow(pow(W//(p*p),-1,p*p),-1,p*p)*j%(p*p)
      for j in range(1,(p*p-1)//2+1)} for p in ps}
assert all(compatible(R[p],p*p,k) for p in ps)
a=[int(x%4==1 and all(x%(p*p) in R[p] for p in ps)) for x in range(W)]
H=W//2
expected=Fraction(H*sum(a),W)
count=sum(a[1:H+1]); minimum=count; phase=0
for x in range(1,W):
    count += a[(x+H)%W]-a[x%W]
    if count<minimum: minimum,phase=count,x
D=minimum-expected
hat=sum(v*exp(-2j*pi*x/W) for x,v in enumerate(a))/W
factor=1/4*prod(abs(sum(exp(-2j*pi*j/(p*p)) for j in range(1,(p*p-1)//2+1))/(p*p)) for p in ps)
assert abs(abs(hat)-factor)<1e-12
assert float(-D)+1e-9>=abs(hat)/sin(pi/W)
print(f'Fourier prefix: W={W}, H={H}, phase={phase}, count={minimum}, expectation={expected}, deficit={-D}')

# Explicit covering by large prime squares. Check every local seed profile
# and every integer in the empty interval, without floating point.
k,L=3,31
ps=[p for p in primes(L) if 2*p>L]
H=k*len(ps)
assert 8*H<L*L
R={p:{-j%(p*p) for j in range(i*k+1,(i+1)*k+1)} for i,p in enumerate(ps)}
assert all(compatible(R[p],p*p,k) for p in ps)
assert all(any((-j)%(p*p) in R[p] for p in ps) for j in range(1,H+1))
print(f'Covering: k={k}, L={L}, primes={ps}, empty interval=(0,{H}]')

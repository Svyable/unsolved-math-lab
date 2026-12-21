from fractions import Fraction as F
from itertools import product
from math import isqrt
def point(w,x,y,z):
    d=w*w+x*x+y*y+z*z
    return [F(w*w+x*x-y*y-z*z,d),F(2*(x*y+w*z),d),F(2*(x*z-w*y),d)], [F(2*(x*y-w*z),d),F(w*w-x*x+y*y-z*z,d),F(2*(y*z+w*x),d)]
checks=0
for q in product(range(-3,4),repeat=4):
    if not any(q):continue
    a,B=point(*q); t=-a[2]
    for z,beta in [(F(3,5),F(4,5)),(F(5,13),F(12,13)),(F(8,17),F(15,17)),(F(7,25),F(24,25))]:
        if t<z:continue
        s2=1-t*t
        for c in map(lambda n:F(n,8),range(1,8)):
            cb=c*beta
            if cb*cb<=s2:continue
            p=(a[0]-cb*B[1])**2+(beta*B[0]+c*a[1])**2
            # p >= (cb - sqrt(s2))^2; compare after squaring only if needed.
            r=cb*cb+s2-p
            assert r<=0 or r*r<=4*cb*cb*s2
            checks+=1
eq=0
for k in range(1,65):
    u=F(k,64)
    t=(1-u*u)/(1+u*u);s=2*u/(1+u*u)
    for c in map(lambda n:F(n,16),range(1,16)):
        beta=F(4,5)
        if s<c*beta:
            a=(s,0,-t);b=(0,beta,0)
            assert (a[0]-c*b[1])**2+(b[0]+c*a[1])**2==(c*beta-s)**2
            eq+=1
def poly(s):return (1-s*s)*(F(12,25)-s)**2-(F(9,25)*s)**2
lo,hi=F(3468634577,10**10),F(3468634578,10**10)
assert poly(lo)>0>poly(hi)
tl,th=F(9379156367,10**10),F(9379156369,10**10)
assert tl*tl<1-hi*hi<1-lo*lo<th*th
def value(t,s):return F(3,5)*(F(34,25)*F(3,5)+F(6,5)*t)-(F(12,25)-s)**2
assert F(114717391,10**8)<value(tl,lo)<value(th,hi)<F(114717393,10**8)
print(f'{checks} exact planar bounds; {eq} exact equality controls; rational scalar enclosure passed')

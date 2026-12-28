"""Exact rational disk-count certificates for whole intervals. Python 3.10+."""
from functools import cache
from math import isqrt
from fractions import Fraction as Q

def sign(lo,hi):
    if lo>0: return 1
    if hi<0: return -1
    raise ArithmeticError("increase precision")

@cache
def count(s):
    if s==0: return 0
    p,q=s.numerator,s.denominator
    top=isqrt(4*p//q)+1
    for bits in [512,1024,2048,4096]:
        T=1<<bits
        def series(m):
            lo,hi=0,T
            for j in range(bits+top,0,-1):
                den=q*j*(j+m)
                lo,hi=T+(-p*hi)//den,T-(p*lo)//den
            return lo,hi
        try:
            a,b=series(0)
            c,d=series(1)
            c,d=p*c//q,-((-p*d)//q)
            flips=extra=0
            prev=sign(c,d)
            for m in range(1,top+1):
                curr=sign(c,d)
                if curr!=prev: flips+=1+2*(m-1)
                if m==top:
                    if curr!=1: raise ValueError("terminal sign")
                    break
                deriv=sign((2*p*a)//q-m*d,-((-2*p*b)//q)-m*c)
                extra+=deriv!=curr
                prev=curr
                a,b,c,d=c,d,m*c+(-p*b)//q,m*d-(p*a)//q
            # The mth Dirichlet count equals the number of later flips.
            # A flip from m to m+1 contributes to orders 1,...,m.
            return 1+flips+2*extra
        except ArithmeticError:
            continue
    raise ArithmeticError(s)

def verify(k,lo,hi,depth):
    global leaves,maxdepth
    if count(k+lo)-count(hi)>k:
        leaves+=1
        maxdepth=max(maxdepth,depth)
        return
    if depth>=22: raise ValueError((k,lo,hi))
    mid=(lo+hi)/2
    verify(k,lo,mid,depth+1)
    verify(k,mid,hi,depth+1)

if __name__=="__main__":
    for a,b,r in [(10,500,Q(3,8)),(500,1000,Q(13,20)),(1000,2000,Q(2,3)),(2000,5001,Q(18,25))]:
        leaves=maxdepth=0
        for k in range(a,b):
            upper=k*r*r/(1-r*r)
            for i in range(-(-upper.numerator//upper.denominator)):
                if count(k+i)-count(i+1)>k:
                    leaves+=1
                    continue
                verify(k,Q(i),min(i+1,upper),0)
        print(a,b,r,leaves,maxdepth,count.cache_info(),flush=True)
    t=Q(711,100)
    if (count(t),count(t+41)) != (12,53):
        raise ArithmeticError("lost the k=41 obstruction")
    print("k=41 disk-only obstruction confirmed")

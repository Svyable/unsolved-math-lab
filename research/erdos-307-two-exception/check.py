"""Independent arithmetic replay: trial division and exact fractions."""
from itertools import product
from math import isqrt, prod
from fractions import Fraction
import json

M=10**15
CUTOFF=50000
LOSS=64695519608
LOW=1999999999900000
UP=2000190125364102

def require(ok,msg):
    if not ok:
        raise RuntimeError(msg)

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def upper(n):
    return (M+n-1)//n

def main():
    ps=[p for p in range(3,11808,2) if prime(p)]
    require(len(ps)==1414 and ps[-1]==11807,"prime prefix")
    u=sum(map(upper,ps))
    losses=[upper(p)-max(upper(p*p),upper(CUTOFF)) for p in ps]
    require(u==UP and min(losses)==LOSS,"exact loss envelope")
    require(u-3*LOSS==1999996038805278 and u-3*LOSS<LOW,"three-exception exclusion")
    D10=prod(ps[:10])
    require(D10==100280245065,"D10")
    tau=Fraction(2)-Fraction(4,D10)
    require(Fraction(LOW,M)<tau,"scaled lower mass")
    require(Fraction(u-3*LOSS,M)<tau,"exact margin")
    require(sum(Fraction(1,p) for p in ps[:1413])>2,"old cutoff fails")
    # Two escape slots remain possible under the lower mass relaxation.
    tail=[50021,50023]
    require(all(prime(p) for p in tail),"two-escape control primality")
    relaxed=ps[:1412]+tail
    require(len(set(relaxed))==1414 and sum(Fraction(1,p) for p in relaxed)>=tau,
            "two-exception lower-mass relaxation")
    tests=solutions=0
    for A,B,c,x,y in product(range(1,9),range(1,9),range(0,6),range(1,16),range(1,16)):
        eq=A*x*y==B*(x+y)+c
        factor=(A*x-B)*(A*y-B)==B*B+A*c
        require(eq==factor,"factor equivalence")
        tests+=1
        if eq:
            solutions+=1
            a,b=A*x-B,A*y-B
            require(a>0 and b>0 and (B*B+A*c)%a==0,"factor positivity/divisibility")
            if x<=y:
                require(a*a<=B*B+A*c,"factor bound")
    require((0*2-1)*(0*3-1)==1 and 0!=1*(2+3)+4,"A=0 falsifier")
    return dict(status="PASS",prime_count=len(ps),last_prime=ps[-1],
                rounded_upper=u,minimum_loss=min(losses),
                three_exception_upper=u-3*LOSS,scaled_floor=LOW,
                exact_margin=str(tau-Fraction(u-3*LOSS,M)),
                factor_checks=tests,positive_equations=solutions,
                scope="numerical gate and algebra; global least-prime transport not checked in Lean")
if __name__=="__main__":
    print(json.dumps(main(),sort_keys=True))

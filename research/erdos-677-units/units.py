"""Exact integer replay of the unit lifting argument for length seven."""
from fractions import Fraction
from math import prod, lcm, gcd

def M(n):
    return lcm(*range(n+1,n+8))

def P(n):
    return prod(range(n+1,n+8))

def defect(n):
    return P(n)//M(n)

def check(cond,detail):
    if not cond:
        raise ArithmeticError(detail)

def threshold(p):
    t=1
    while p**t<=6:
        t+=1
    return t

def unit_lift(r,p,t,e,target):
    """Return the residue of n mod p^(t+e) giving M(n)/p^t = target mod p^e."""
    pt=p**t
    a=gcd(60,pt)
    j=next(i for i in range(1,8) if (r+i)%a==0)
    C=prod(i-j for i in range(1,8) if i!=j)
    D=defect(r)
    while C%p==0:
        check(D%p==0,(r,p,j))
        C//=p
        D//=p
    check(D%p!=0 and target%p!=0,(r,p,j,D))
    inv=pow(C,-1,p)
    # Compute G(u) directly by factoring p out of the six remaining terms.
    def G(u,mod):
        val=u
        for i in range(1,8):
            if i==j:
                continue
            b=i-j
            power=1
            while b%p==0:
                b//=p
                power*=p
            val=val*(b+pt//power*u)%mod
        return val*pow(D,-1,mod)%mod
    u=0
    q=1
    for _ in range(e):
        err=target-G(u,q*p)
        check(err%q==0,(r,p,u,err))
        u+=q*((err//q*D*inv)%p)
        q*=p
        check(G(u,q)==target%q,(r,p,u,q))
    return (pt*u-j)%(q*pt),q*pt

def lift(r,requirements,lo):
    n,B=r,60
    for p,t,e,w in requirements:
        x,H=unit_lift(r,p,t,e,w)
        g=gcd(H,B)
        check((x-n)%g==0,(n,x,H))
        n+=B*(((x-n)//g*pow(B//g,-1,H//g))%(H//g))
        B=lcm(B,H)
    n+=B*max(0,(lo-n+B-1)//B)
    check(n>=lo and n%60==r,n)
    v=M(n)
    for p,t,e,w in requirements:
        check(v%p**(t+e)==p**t*(w%p**e),(r,n,p,t,e,w))
    return n,B

def main():
    for n in range(3600):
        layers=prod(p**max(0,(n+7)//d-n//d-1) for p,d in [(2,2),(2,4),(3,3),(5,5)])
        check(layers==defect(n)==defect(n%60),n)
    pairs=[(i,j) for i in range(60) for j in range(60) if defect(i)<defect(j)]
    ratios={Fraction(defect(j),defect(i)) for i,j in pairs}
    check(len(pairs)==1605 and len(ratios)==22,ratios)
    print(len(pairs),'increasing pairs',*sorted(ratios))
    # Shift by one less than the threshold. A block starting at 4 mod 60
    # contains 8, a multiple of 8, when the start is exactly 4.
    check(M(4)%8==0 and M(0)%8!=0,'2-adic boundary')
    check(M(0)==420 and M(7)!=420,'strict disjointness')
    for shift in [0,2]:
        req=[(p,threshold(p)+shift,e,w) for p,e,w in
             [(2,10,37),(3,7,23),(5,5,31),(7,4,9),(11,3,17),(17,2,8)]]
        vals=[lift(i,req,10**12) for i in range(60)]
        H=prod(p**(t+e) for p,t,e,_ in req)
        tested=0
        for i,(n,_) in enumerate(vals):
            for j,(m0,B) in enumerate(vals):
                m=m0+B*max(0,(n+7-m0+B-1)//B)
                check(m>=n+7 and m%60==j and (M(m)-M(n))%H==0,(n,m))
                check((P(m)*defect(i)-P(n)*defect(j))%H==0,(n,m))
                for p,t,e,w in req:
                    check(M(m)%p**(t+e)==p**t*(w%p**e),(m,p))
                if (i,j)==(0,4):
                    check(P(m)!=5*P(n) and M(n)!=M(m),(n,m))
                    print('ratio 5, congruent but unequal',n,m)
                tested+=1
        print('threshold increment',shift,'pairs checked',tested,'modulus',H)

if __name__=='__main__':
    main()

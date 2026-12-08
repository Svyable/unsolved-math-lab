"""Exact small-field trace counts and integer exponent checks (not proofs of asymptotics)."""
from itertools import product

class Quad:
    def __init__(self,p):
        self.p=p; self.q=p*p
        self.delta=1 if p==2 else next(d for d in range(2,p) if pow(d,(p-1)//2,p)==p-1)
    def add(self,x,y):
        p=self.p; return (x%p+y%p)%p+p*((x//p+y//p)%p)
    def mul(self,x,y):
        p=self.p; a,b=x%p,x//p; c,d=y%p,y//p
        return (a*c+self.delta*b*d)%p+p*((a*d+b*c+(b*d if p==2 else 0))%p)
    def neg(self,x):
        p=self.p; return (-x%p)+p*((-(x//p))%p)
    def pow(self,x,n):
        y=1
        while n:
            if n&1:y=self.mul(y,x)
            x=self.mul(x,x);n//=2
        return y

def trace_fibers(p):
    F=Quad(p); q=F.q
    frob=[F.pow(a,p) for a in range(q)]
    anti=[a for a in range(q) if frob[a]==F.neg(a)]
    assert len(anti)==p
    counts=[0]*p; z=[0]*p
    for a in range(q):
        t=F.add(a,frob[a]); assert 0<=t<p
        norm=F.mul(a,frob[a]); assert 0<=norm<p
        if norm==1:z[t]+=1
        for b,c in product(anti,repeat=2):
            if F.add(norm,F.neg(F.mul(b,c)))==1:counts[t]+=1
    assert all(z[t]<=2 and counts[t]==p*(p-1)+p*z[t] for t in range(p))
    return counts

def exponents(max_dimension=300):
    cases=0
    for d in range(2,max_dimension+1):
        for r in range((d+3)//4,d//2+1):
            D=2*r*(d-r)
            for a in range(r+1):
                b=r-a
                L=D-2*a*(r-a)-2*b*(d-r-b)
                assert 4*L-(4*D-d*d)==(d-4*r+4*a)**2
                assert 8*L>=d*d
                assert 4*D-d*d+1-5*L<=1-L
                cases+=1
    return cases

if __name__=='__main__':
    n=0
    for p in (2,3,5,7,11,13,17,19):
        cs=trace_fibers(p); n+=p
        print(f'F_{p*p}: {p} trace fibers, count range {min(cs)}..{max(cs)}')
    print(f'Trace fibers verified: {n}; exponent cases: {exponents()}')

"""Independent finite Stormer enumeration using normalized Pell rank valuations.
No Lehmer completeness bound used; see accompanying Lean module.
"""
from math import isqrt, prod
import json
import argparse
PRIMES=(2,3,5,7,11,13,17,19,23,29,31,37,41)
COUNTS=(1,4,10,23,40,68,108,167,241,345,482,653,869)

def req(h,msg):
    if not h: raise ArithmeticError(msg)

def fundamental(D):
    a0=isqrt(D)
    req(a0*a0<D,('square',D))
    m,den,a=0,1,a0
    x0,x,y0,y,j=0,1,1,0,0
    while True:
        x0,x,y0,y=x,a*x+x0,y,a*y+y0
        m=den*a-m
        den=(D-m*m)//den
        a=(a0+m)//den
        j+=1
        if x*x-D*y*y==1:
            return x,y,j

def strip(n, primes):
    req(n>0,('strip',n))
    pmax=1
    for p in primes:
        if n%p==0:
            pmax=p
            while n%p==0: n//=p
    return n,pmax

def vp(n,p):
    req(n>0,('valuation',n,p))
    k=0
    while n%p==0: k+=1; n//=p
    return k

def rank(a,p):
    u,v=0,1
    for i in range(1,p*p+1):
        if v%p==0: return i
        u,v=v,(2*(a%p)*v-u)%p
    raise ArithmeticError(('rank missing',a%p,p))

def U(a,k):
    u,v=0,1
    for _ in range(k): u,v=v,2*a*v-u
    return u

def rank_cap(a,primes):
    ranks=[rank(a,p) for p in primes]
    C=prod(p**vp(U(a,m),p) for p,m in zip(primes,ranks))
    # If U_n is smooth, U_n divides n*C. U_{n+1} >= 2 U_n;
    # once U_n>n*C, inequality persists forever.
    k,u,v=0,0,1
    while u<=k*C:
        k,u,v=k+1,v,2*a*v-u
    return k-1,C,ranks

def enumerate_pairs(primes):
    ds=[1]
    for p in primes: ds += [p*d for d in ds]
    req(len(set(ds))==2**len(primes),'squarefree coverage')
    pairs=set(); retained=skipped=checked=steps=rank_checks=0
    max_bound=0; max_rank=0; hist={}; maxbits=0
    for D in sorted(ds)[1:]:
        a,y1,j=fundamental(D);steps+=j;maxbits=max(maxbits,a.bit_length())
        if strip(y1,primes)[0]!=1: skipped+=1;continue
        retained+=1
        bound,C,ranks=rank_cap(a,primes);rank_checks+=len(ranks)
        max_rank=max(max_rank,max(ranks));max_bound=max(max_bound,bound)
        hist[bound]=hist.get(bound,0)+1
        x,y,u,v=1,0,0,1
        for k in range(1,bound+1):
            x,y=x*a+D*y*y1,x*y1+y*a
            u,v=v,2*a*v-u
            req(y==y1*u,('normalize',D,k))
            req(x*x-D*y*y==1,('norm',D,k))
            for p,m in zip(primes,ranks):
                expected=vp(U(a,m),p)+vp(k//m,p) if k%m==0 else 0
                req(vp(u,p)==expected,('valuation',D,k,p,m))
            checked+=1
            if x%2==0: continue
            n=(x-1)//2
            if n>0 and strip(n,primes)[0]==1 and strip(n+1,primes)[0]==1: pairs.add(n)
    pairs=sorted(pairs)
    counts=[sum(strip(n,primes)[1]<=p and strip(n+1,primes)[1]<=p for n in pairs) for p in primes]
    req(counts==list(COUNTS[:len(primes)]),('counts',counts))
    sub31=[n for n in pairs if strip(n,primes)[1]<=31 and strip(n+1,primes)[1]<=31]
    req(sub31[-1]+1==1611308700,('31 cap',sub31[-1]+1))
    hits=[(n,n+1,strip(n,primes)[1]) for n in pairs if strip(n+1,primes)[1]==3]
    missing=[p for p in primes if all(h[2]!=p for h in hits)]
    req(missing==[3,31],('missing',missing))
    return dict(classes=len(ds)-1,retained=retained,skipped=skipped,checked_powers=checked,cf_steps=steps,
        rank_checks=rank_checks,valuation_checks=checked*len(primes),max_rank=max_rank,max_bound=max_bound,
        bound_histogram=hist,max_x_bits=maxbits,counts=counts,largest_successor=pairs[-1]+1,missing=missing)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--max-prime',type=int,choices=[31,41],default=31)
    args=ap.parse_args()
    primes=tuple(p for p in PRIMES if p<=args.max_prime)
    for p in primes:
        for a in range(p):
            m=rank(a,p)
            req(m<=p+1,('small rank',a,p,m))
    print(json.dumps(enumerate_pairs(primes),sort_keys=True))
if __name__=='__main__':main()

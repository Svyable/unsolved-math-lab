"""Integer-only replay for the bounded Hickerson classification. Python 3.10+."""
from bisect import bisect_left
from itertools import product
from math import factorial, isqrt, prod

LOW, STOP = 2**115, factorial(43)
B = 300
F = [factorial(j) for j in range(2*B+2)]
PRIMES = tuple(p for p in range(2,len(F))
               if all(p%d for d in range(2,isqrt(p)+1)))

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

def vf(n,p):
    s=0
    while n:
        n//=p
        s+=n
    return s

def block(n,d):
    return prod(range(n-d+1,n+1))

def valmax(b):
    return max(m for m in range(2*b+2) if vf(m,2)<=b)

def table(p):
    """[b][c]: maximum product with factorial valuation costs <= (b,c)."""
    C=B
    Q=[[1]*(C+1) for _ in range(B+1)]
    for j in range(2,len(F)):
        s,t=vf(j,2),vf(j,p)
        for b in range(s,B+1):
            src,dst=Q[b-s],Q[b]
            for c in range(t,C+1):
                x=src[c-t]*F[j]
                if x>dst[c]:
                    dst[c]=x
    return Q

def residues(mods,d):
    M=prod(mods)
    coeff=[(M//q)*pow(M//q,-1,q) for q in mods]
    return {(sum(i*c for i,c in zip(js,coeff))%M)
            for js in product(range(d),repeat=len(mods))}

def not_smooth(n,d,b):
    z=block(n,d)
    largest=valmax(b)
    for p in PRIMES:
        if p>largest: break
        while z%p==0:
            z//=p
    return z!=1

def main():
    for n,parts in [(9,(7,3,3,2)),(10,(7,6)),(10,(7,5,3)),(16,(14,5,2))]:
        require(n-parts[0]>=2 and factorial(n)==prod(map(factorial,parts)),
                ('known witness',n,parts))
    for d in range(2,6):
        mods=(8,9,5)
        require(residues(mods,d)=={n for n in range(prod(mods))
                     if all(any((n-i)%q==0 for i in range(d)) for q in mods)},
                ('small CRT control',d))
    D={p:table(p) for p in (2,3,5,7,11)}
    def ref(b,c,j,p):
        if j<2: return 1
        s,t=vf(j,2),vf(j,p)
        return max(F[j]**u*ref(b-u*s,c-u*t,j-1,p)
                   for u in range(b//s+1) if u*t<=c)
    for p,Q in D.items():
        for b in range(8):
            for c in range(8):
                require(Q[b][c]==ref(b,c,2*b+1,p),('small knapsack control',p,b,c))
    for k in range(115,290):
        for d in (7,8,9):
            b=k+vf(d-1,2)
            require(D[2][b][b]<block(2**k,d),('large gap',k,d))
    print('large gaps 7–9: 525 exact dyadic exclusions')
    m=STOP
    mods=[p**vf(43,p) for p in PRIMES if p<=43]
    require(prod(mods)==m,'43! prime powers')
    ends={n for n in residues(mods,2) if LOW<=n<STOP}
    for n in ends:
        require(not_smooth(n,2,n.bit_length()-1),('gap 2 survivor',n))
    print('gap 2 large-factor branch: %d CRT endpoints, zero smooth survivors'%len(ends))
    for d in range(3,7):
        count=direct=tried=0
        for k in range(115,(STOP-1).bit_length()):
            lo,hi=2**k,min(2**(k+1)-1,STOP-1)
            b=k+vf(d-1,2)
            L=block(lo,d)
            if D[2][b][b]<L:
                direct+=1
                continue
            qs=[]
            for p,Q in D.items():
                row=Q[b]
                c=bisect_left(row,L)
                require(c<len(row),('valuation array cap',d,k,p))
                e=c-vf(d-1,p)
                if e>0:
                    qs.append(p**e)
            M=1; mods=[]
            for q in sorted(qs,reverse=True):
                mods.append(q)
                M*=q
                if M>hi:break
            require(M>hi,('CRT modulus cap',d,k))
            R=residues(mods,d)
            tried+=len(R)
            for n in R:
                if lo<=n<=hi:
                    count+=1
                    require(not_smooth(n,d,b),('gap survivor',d,k,n))
        print('gap %d: %d direct bins; %d CRT residues; %d endpoints; zero smooth survivors'%
              (d,direct,tried,count))
    print('computational portion verified for n < 43!; see PROOF.md for published inputs')
if __name__=='__main__':
    main()

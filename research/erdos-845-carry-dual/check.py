from collections import defaultdict
from itertools import product
from math import sqrt

def req(ok, msg):
    if not ok:
        raise AssertionError(msg)

def f(m,b,n):
    return m*((n+b)//2)

def g(m,b,h):
    return 0 if not h else 2*((h-1)//m+1)-b

def step_checks():
    total=0
    for m,b,n,h in product(range(1,12),range(2),range(64),range(64)):
        req((h<=f(m,b,n)) == (g(m,b,h)<=n), (m,b,n,h))
        total+=1
    for m,n in product(range(1,12),range(128)):
        req(f(m,0,n)+f(m,1,n)==m*n, (m,n,'mean'))
    return total

def carry_experiment(p,j):
    a=p**j
    L=(a-1).bit_length()-1
    powers=[]
    w=a
    for i in range(1,L+2):
        while w>1 and (1<<i)*(w//p)>=a:
            w//=p
        powers.append(w)
        req(a<=(1<<i)*w<p*a, (p,j,i,'actual weight'))
    ms=[]
    for u,v in zip(powers,powers[1:]):
        req(u%v==0 and u//v in (1,p), (p,j,'ratio'))
        ms.append(u//v)
    D=(p-1)*a
    n0,r=divmod(D,2*powers[0])
    req(r==0, 'initial carry')
    F={n0:1}
    for m in ms:
        N=defaultdict(int)
        for n,c in F.items():
            for b in (0,1):
                N[f(m,b,n)]+=c
        F=N
    B={1:1}
    for m in reversed(ms):
        N=defaultdict(int)
        for h,c in B.items():
            for b in (0,1):
                N[g(m,b,h)]+=c
        B=N
    den=1<<L
    s=sum(c for n,c in F.items() if n>0)
    dual=sum(c for h,c in B.items() if h<=n0)
    req(sum(F.values())==sum(B.values())==den, 'path mass')
    req(s==dual, 'survival duality')
    req(sum(n*c for n,c in F.items())*(1<<(L+1))*powers[-1]==D*den, 'absolute mean')
    print(f'p={p} j={j} L={L} scaled={s/den*sqrt(L):.6f} states={len(F)}/{len(B)}')

if __name__=='__main__':
    print(f'PASS: {step_checks()} exact step threshold checks')
    for p,j in product((3,5,7),(4,16,64,256,1024)):
        carry_experiment(p,j)
    print('PASS: 15 exact forward/backward survival comparisons; not an asymptotic proof.')

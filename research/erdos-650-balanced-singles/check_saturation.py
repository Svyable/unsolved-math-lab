"""Exact independent missing-cell and progression-closure controls."""
from itertools import combinations, product

def require(ok,msg):
    if not ok: raise RuntimeError(msg)

def main():
    N,k=10,72
    rows={a:[t for t in range(1,3*N) if (k+t)%a==0] for a in [5,6,7]}
    G=set().union(*map(set,rows.values()))
    L=sorted(x for x in G if x<=N)
    M=sorted(x for x in G if N<x<=2*N)
    R=sorted(x for x in G if x>2*N)
    require(L==[3,5,6,8] and M==[12,13,18,19] and R==[23,24,26,28], 'actual 4/4/4 geometry')
    require({tuple(t for t in row if N<t<=2*N) for row in rows.values()}=={(12,18),(12,19),(13,18)},'three actual corners without saturation')
    require(6-5==13-12,'forbidden gap false without saturation')
    count=0
    for n in range(1,11):
        for k in range(3*n+1):
            for a in range(1,n+1):
                P=[x for x in range(k+1,k+3*n) if x%a==0]
                l=[x for x in P if x<=k+n]
                m=[x for x in P if k+n<x<=k+2*n]
                r=[x for x in P if k+2*n<x]
                if len(m)>=3:
                    require(len(l)>=2 and len(r)>=2,'outer closure')
                    require(l[-2]==l[-1]-a and r[1]==r[0]+a,'adjacent outer hits')
                    count+=1
    cases=0
    for L in combinations(range(-3,4),2):
        for R in combinations(range(-3,4),2):
            H=set(product(L,R))
            for p in H:
                E=H-{p};v1,w1=p
                v0=next(x for x in L if x!=v1)
                w0=next(y for y in R if y!=w1)
                require(E=={(v0,w0),(v0,w1),(v1,w0)},'corner extraction')
                cases+=1
    require((count,cases)==(403,1764),'coverage')
    print('PASS',count,'actual three-hit closure cases;',cases,'missing-cell controls; n=10 start=72 no-saturation falsifier')
if __name__=='__main__': main()

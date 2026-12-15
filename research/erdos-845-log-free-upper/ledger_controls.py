from itertools import product
from math import lcm

def req(ok, tag):
    if not ok: raise AssertionError(tag)

def delay_weight(r, n):
    return 1 + min(r, (n & -n).bit_length()-1)

def scan(ms,t,n):
    for u in range(t,len(ms)):
        m=ms[u]
        if n%m: return u,n,u-t
        n=2*(n//m)
    return None

def schedule(ms):
    L=len(ms); w=[2**L]
    for m in ms:
        req(w[-1]*m%2==0,'mesh denominator')
        w.append(w[-1]*m//2)
    D=min(w)
    Q=D*lcm(*(2**t*v for t,v in enumerate(w)))
    counts=[1]; heights=[]; E=[]
    for t in range(L+1):
        h=[Q*D*c//(2**t*w[t]) for c in counts]
        req(sum(h)*w[t]==Q*D,'mass scale')
        req(all(a>=b>=0 for a,b in zip(h,h[1:])), 'monotonicity')
        num=w[t]*sum(x*x for x in h)
        req(num%D==0, 'integer energy')
        heights.append(h); E.append(num//D)
        if t<L:
            m=ms[t]; counts=[s for i in range(0,len(counts),m) for s in [sum(counts[i:i+m])]*2]
    def J(t,n):
        h=heights[t]
        if n<=0 or n>len(h): return 0
        return h[n-1]-(h[n] if n<len(h) else 0)
    def A(t,n): return J(t,n) if n%ms[t] else 0
    events=0; cases=0; nonzero=0
    for N in sorted(set([1,2,3,4,5,8,13,21, max(1,min(50,2*Q//heights[-1][0]))])):
        src=[(t,n) for t in range(L) for n in range(1,N+1) if n*w[t]<=N*D and N<2**(L-t)]
        seen=set(); mass=0
        for t,n in src:
            q=scan(ms,t,n)
            req(q is not None,'deadline');u,z,d=q
            req(u<L and 1<=z<=N and 0<=d<delay_weight(L,z), 'slot bounds')
            req(z*w[u]==n*w[t] and u==t+d,'physical invariant')
            req(q not in seen,'injectivity');seen.add(q)
            req(J(t,n)<=A(u,z),'mass persistence');mass+=J(t,n);nonzero+=int(J(t,n)>0)
        weights=[(delay_weight(L,n),A(t,n)) for t in range(L) for n in range(1,N+1)]
        dot=sum(a*b for a,b in weights);normA=sum(a*a for a,b in weights);normB=sum(b*b for a,b in weights)
        req(sum(A(u,n) for u,n,d in seen)<=dot and mass<=dot,'actual source budget')
        req(normA<=6*N*L,'rectangular weight norm')
        for t in range(L): req(sum(A(t,n)**2 for n in range(1,N+1))<=2*(E[t]-E[t+1]),'local energy')
        req(normB<=2*(E[0]-E[L]),'energy telescoping')
        req(mass*mass <= (6*N*L)*2*(E[0]-E[L]), 'global bound')
        events+=len(src);cases+=1
    return cases,events,nonzero

def reverse_schedule(p,j):
    a=p**j; k=(a-1).bit_length(); z=a; ws=[]
    for i in range(1,k+1):
        while z>1 and 2**i*(z//p)>=a:z//=p
        ws.append(z)
    return [u//v for u,v in zip(ws,ws[1:])][::-1]

def main():
    schedules=cases=events=nonzero=0
    for ms in [s for l in range(6) for s in product((1,3,5),repeat=l)]+[reverse_schedule(p,j) for p in (3,5,7) for j in (2,4,8,16,32,64)]:
        c,e,n=schedule(ms);schedules+=1;cases+=c;events+=e;nonzero+=n
    print(f'PASS: {schedules} schedules; {cases} ledger cases; {events} distinct actual routed source slots; {nonzero} positive-height source occurrences')
if __name__=='__main__': main()

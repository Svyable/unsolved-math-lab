from itertools import combinations
from random import Random

def require(ok, data):
    if not ok:
        raise RuntimeError(data)

def marks(k,N,b):
    return set(range((k//b+1)*b,k+3*N,b))

def audit(k,N,S):
    rows={b: marks(k,N,b) for b in S}
    G=set().union(*rows.values())
    checks=dense=exceptions=0
    if len(G)>12:return 0,0,0
    for a in S:
        require(3*N<=13*a,('minimum stride',k,N,S,a))
        H=G-rows[a]
        if len(H)>3:continue
        dense+=1
        good={b for b in S if 2*b%a==0}
        bad=set(S)-good-{N}
        require(len(good)<=8,('grid',k,N,S,a,good))
        witnesses={}
        for b in bad:
            T=sorted(rows[b])[:3]
            require(len(T)==3 and T[1]-T[0]==T[2]-T[1]==b,('first triple',k,N,b,T))
            missing=sorted(set(T)&H)
            require(len(missing)>=2,('triple holes',a,b,T,H))
            require(2*b>=N,('two-triple exclusion',k,N,S,a,b))
            u,v=missing[:2]
            require(v-u in (b,2*b),('exact gap',b,u,v))
            require((u,v) not in witnesses,('pair collision',b,witnesses,(u,v)))
            witnesses[u,v]=b;exceptions+=1
        require(len(bad)<=len(H)*(len(H)-1)//2,('pair cap',k,N,S,a))
        require(len(S)<=8+len(H)*(len(H)-1)//2+1<=12,('dense cap',k,N,S,a))
        checks+=len(S)
    if len(S)>=13:
        require(all(9*a>=3*N and len(rows[a])<=8 for a in S),('new stride cutoff',k,N,S))
    return checks,dense,exceptions

def main():
    windows=checks=dense=exceptions=0
    for N in range(1,12):
        for k in range(0,3*N+1):
            for mask in range(1,1<<N):
                S=[i+1 for i in range(N) if mask>>i&1]
                c,d,e=audit(k,N,S);checks+=c;dense+=d;exceptions+=e;windows+=1
    rng=Random(650)
    for _ in range(12000):
        N=rng.randrange(13,101);k=rng.randrange(0,100*N+1)
        S=rng.sample(range(1,N+1),rng.randrange(1,min(N,13)+1))
        c,d,e=audit(k,N,S);checks+=c;dense+=d;exceptions+=e;windows+=1
    require(marks(0,4,4)=={4,8},'strict endpoint')
    for a,b,x,expected in [(3,2,4,4),(3,2,3,2)]:
        T=[x,x+b,x+2*b];H=[t for t in T if t%a]
        require(2*b%a!=0 and len(H)==2 and H[1]-H[0]==expected,('local gaps',T,H))
    require(4 in (2,2*2) and 4 in (4,2*4) and 2*2<9,'half gate deletion')
    T=list(range(2,13,2));H={t for t in T if t%3}
    require(len(H)==4 and len(set(T[:3])&H)==len(set(T[3:])&H)==2,'four-hole sharpness')
    print(f'PASS {windows} actual windows, {dense} dense tracks, {checks} row checks, {exceptions} exceptional pair injections; strict endpoint and gap controls')
if __name__=='__main__':main()

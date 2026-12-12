from itertools import combinations
from random import Random


def require(ok, context):
    if not ok:
        raise RuntimeError(context)


def marks(k, N, b):
    return set(range((k//b+1)*b, k+3*N, b))


def check(k,N,S):
    rows = {b: marks(k,N,b) for b in S}
    G = set().union(*rows.values())
    if len(G)>12 or any(8*b<3*N for b in S):
        return (0,0,0,0,0)
    overlaps = 0
    for a,b in combinations(S,2):
        if 2*a<N and 2*b<N:
            C=sorted(rows[a]&rows[b])
            require(len(C)<=2 and all(2*(v-u)>=3*N for u,v in combinations(C,2)),('overlap',k,N,a,b,C))
            overlaps+=1
    cases=thin=thick=transfers=0
    for a in S:
        H=G-rows[a]
        if 2*a>=N or len(H)>5:continue
        good={c for c in S if 2*c%a==0}
        bad=set(S)-good-{N}
        small={c for c in bad if 2*c<N}
        require(len(small)<=1,('small uniqueness',k,N,S,a,H,small))
        require(len(good)<=4,('primary grid',k,N,S,a,good))
        if not small:continue
        cases+=1
        b=next(iter(small)); F=H&rows[b]
        require(len(F)>=4,('four holes',k,N,a,b,H,F))
        grid={c for c in bad if 2*c%b==0}; off=bad-grid
        Q={p for p in combinations(sorted(H),2) if not set(p)<=F}
        used={}
        for c in off:
            require(N<=2*c<N*2,('off grid half gate',c))
            triple=sorted(rows[c])[:3]
            eligible=[p for p in combinations(sorted(set(triple)&H),2) if p in Q and p[1]-p[0] in (c,2*c)]
            require(bool(eligible),('off grid pair',k,N,a,b,c,H,F,triple))
            p=eligible[0]
            require(p not in used,('collision',c,used,p));used[p]=c;transfers+=1
        require(len(off)<=len(Q)<=4,('pair cap',k,N,a,b,F,Q))
        if 5*b<=2*N:
            thick+=1
            require(len(F)==5 and not off and len(grid)<=5,('thick saturation',k,N,S,a,b,F,off,grid))
        else:
            thin+=1
            require(len(grid)<=3,('thin secondary grid',k,N,S,a,b,grid))
        require(len(bad)<=7 and len(S)<=12,('capacity',k,N,S,a,b,good,bad))
    return overlaps,cases,thin,thick,transfers


def main():
    counts=[0]*5;windows=0
    def run(k,N,S):
        nonlocal windows
        for i,v in enumerate(check(k,N,S)):counts[i]+=v
        windows+=1
    for N in range(1,12):
        for k in range(3*N+1):
            for mask in range(1,1<<N):
                run(k,N,[i+1 for i in range(N) if mask>>i&1])
    rng=Random(65005)
    for _ in range(20000):
        N=rng.randrange(12,151);k=rng.randrange(100*N+1)
        lo=(3*N+7)//8
        run(k,N,rng.sample(range(lo,N+1),rng.randrange(1,min(N-lo+1,13)+1)))
    run(25,13,[5,6])
    for N in range(12,41):
        for a,b in combinations(range((3*N+7)//8,(N+1)//2),2):
            for k in range(4*N):
                run(k,N,[a,b])
                for c in range((N+1)//2,N+1):
                    run(k,N,[a,b,c])
    # Two actual small rows can meet twice; relaxing the lower stride
    # bound admits three common marks in a strict 3N window.
    require(marks(11,9,3)&marks(11,9,4)=={12,24,36},'lower bound deletion')
    require(len(marks(0,11,5)&marks(0,11,6))==1,'strict positive control')
    require(counts[2]>0 and counts[3]>0,'both branches exercised')
    print('PASS',windows,'windows; overlap pairs / saturation cases / thin / thick / off-grid transfers:',counts)

if __name__=='__main__':main()

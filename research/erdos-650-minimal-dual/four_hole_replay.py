from random import Random
from dense_track_replay import marks,require

def check(k,N,S):
    rows={b:marks(k,N,b) for b in S};G=set().union(*rows.values())
    if len(G)>12:return (0,0,0,0)
    cases=small_cases=large_cases=edges=0
    for a in S:
        H=G-rows[a]
        if len(H)>4:continue
        cases+=1
        good={b for b in S if (2*b)%a==0}
        bad=set(S)-good-{N}
        small={b for b in bad if 2*b<N}
        if small:
            small_cases+=1
            for b in small:
                require(len(H)==4 and H<=rows[b],('exhaustion',N,k,a,b,H))
                require(3*N<=8*b,('eight-hit bound',N,k,a,b,H))
                require(all(2*c%b==0 for c in bad),('grid transfer',N,k,a,b,bad))
                require(len(bad)<=5,('exceptional grid',N,k,a,b,bad))
                edges+=len(bad)
        else:
            large_cases+=1
            require(len(bad)<=len(H)*(len(H)-1)//2,('large injection',N,k,a,bad,H))
        if N<=3*a:
            require(len(good)<=6,('good cap',N,k,a,good))
            if small:require(len(S)<=12,('small dense cap',N,k,S,a))
            elif N==3*a:require(N not in set(S)-good and len(S)<=12,('aligned cap',N,k,S,a))
            else:require(len(good)<=5 and len(S)<=12,('strict cap',N,k,S,a))
    if len(S)>=13:require(all(len(rows[a])<=7 and 3*N<=8*a for a in S),('seven-hit gate',N,k,S))
    return cases,small_cases,large_cases,edges

def main():
    counts=[0]*4;windows=0;small_witness=None
    def run(k,N,S):
        nonlocal windows,small_witness
        c=check(k,N,S)
        for i,v in enumerate(c):counts[i]+=v
        if c[1] and small_witness is None:small_witness=(k,N,S)
        windows+=1
    for N in range(1,12):
        for k in range(3*N+1):
            for mask in range(1,1<<N):run(k,N,[i+1 for i in range(N) if mask>>i&1])
    rng=Random(650)
    for _ in range(12000):
        N=rng.randrange(13,101);k=rng.randrange(0,100*N+1)
        run(k,N,rng.sample(range(1,N+1),rng.randrange(1,min(N,13)+1)))
    require(counts[1]>0 and counts[2]>0,'both branches')
    T=list(range(2,13,2));H={t for t in T if t%3}
    require(H=={2,4,8,10},'four-hole boundary')
    require(marks(4,5,2)-marks(4,5,3)=={8,10,14,16},'actual control')
    print('PASS',windows,'windows; dense/small/large/transfer',counts,'small witness',small_witness)
if __name__=='__main__':main()

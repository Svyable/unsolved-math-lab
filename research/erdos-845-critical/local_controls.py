from random import Random

def require(ok,msg):
    if not ok: raise AssertionError(msg)

def weights(p,t):
    out=[]; a=z=1
    while z<t: z*=p
    while a<p*t:
        while z>1 and a*(z//p)>=t: z//=p
        out.append(a*z); a*=2
    return out

def reference_weights(p,t):
    out=[]; a=1
    while a<p*t:
        z=a
        while z<t: z*=p
        out.append(z); a*=2
    return out

def decode(ws,d,r):
    s=0; chosen=[]
    for i in range(d):
        require((r-s)%2**i==0,'prefix parity invariant')
        if (r-s)//(2**i)%2:
            chosen.append(ws[i]); s+=ws[i]
    return chosen,s

def cross(p,X):
    lo=1; hi=4*X+1
    while hi-lo>1:
        m=(lo+hi)//2
        if sum(weights(p,m))<=4*X: lo=m
        else: hi=m
    return lo

def main():
    rng=Random(845); cases=complete=sampled=reference=0; max_depth=0
    for p in [3,5,7,9,11]:
        for t in range(1,501):
            require(weights(p,t)==reference_weights(p,t),('window',p,t)); reference+=1
        T=2**(4*p)
        X0=(sum(weights(p,T))+3)//4
        for i in list(range(25))+[48,96,192,384,768]:
            X=X0*2**i + (rng.randrange(1,1024) if i else 0)
            t=cross(p,X); ws=weights(p,t); k=len(ws); H=p*t
            K=(p*X-1).bit_length()
            require(2*X<sum(ws)<=4*X and k>=4*p and sum(weights(p,t+1))>4*X,('scale',p,X))
            require(H*K<=12*p*X,('width',p,X))
            for d in sorted(set([K//(12*p),k//(4*p)])):
                require(4*p*d<=k,('depth',p,X,d))
                max_depth=max(max_depth,d)
                M=2**d
                exhaustive=d<=8
                rs=list(range(M)) if exhaustive else [0,1,M//2,M-1,-1,-M+1]+[rng.randrange(-M,2*M) for _ in range(64)]
                for r in rs:
                    chosen,s=decode(ws,d,r)
                    require(s<=X,('prefix budget',p,X,r))
                    for w in ws[d:]:
                        if s>=X: break
                        chosen.append(w); s+=w
                    require(X<=s<X+H and (s-r)%M==0,('local witness',p,X,r))
                    require(sum(chosen)==s and len(chosen)==len(set(chosen)) and max(chosen)<p*min(chosen),'actual short witness')
                    if exhaustive: complete+=1
                    else: sampled+=1
            cases+=1
    print(f'PASS: {reference} reference windows; {cases} arithmetic cutoffs; {complete} exhaustive residue witnesses; {sampled} sampled large-modulus witnesses; max depth {max_depth}')
if __name__=='__main__': main()

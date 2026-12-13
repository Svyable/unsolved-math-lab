from math import isqrt

def require(ok,msg):
    if not ok: raise AssertionError(msg)
def weights(p,t):
    out=[]; a=1
    while a<p*t:
        z=a
        while z<t: z*=p
        out.append(z); a*=2
    return out
def decode(ws,d,r):
    s=0
    for i in range(d):
        if (r-s)//(2**i)%2: s+=ws[i]
    return s

def cross(p,X):
    lo=1; hi=4*X+1
    while hi-lo>1:
        m=(lo+hi)//2
        if sum(weights(p,m))<=4*X: lo=m
        else: hi=m
    return lo
def main():
    cases=residues=0
    for p in [3,5,7,9,11]:
        T=2**(4*p)
        X0=(sum(weights(p,T))+3)//4
        for i in range(25):
            X=X0*2**i
            t=cross(p,X); ws=weights(p,t); k=len(ws); H=p*t
            K=(p*X-1).bit_length()
            require(2*X<sum(ws)<=4*X and k>=4*p,('scale',p,X))
            require(H*K<=12*p*X,('width',p,X))
            d=K//(12*p)
            require(4*p*d<=k,('global/local depth',p,X))
            for r in range(2**d):
                s=decode(ws,d,r)
                require(s<=X,('prefix budget',p,X,r))
                for w in ws[d:]:
                    if s>=X: break
                    s+=w
                require(X<=s<X+H and (s-r)%2**d==0,('local witness',p,X,r))
                residues+=1
            cases+=1
    print(f'PASS: {cases} arithmetic cutoff cases; {residues} complete residue witnesses')
if __name__=='__main__': main()

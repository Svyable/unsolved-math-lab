from itertools import product
from math import lcm

def req(ok, label):
    if not ok: raise AssertionError(label)

def profile(ms):
    L=len(ms); w=[2**L]
    for m in ms:
        req(w[-1]*m%2==0,'integer mesh')
        w.append(w[-1]*m//2)
    D=min(w); Q=D*lcm(*(2**t*v for t,v in enumerate(w)))
    counts=[1]; h=[]; E=[]
    for t in range(L+1):
        hs=[Q*D*c//(2**t*w[t]) for c in counts]
        req(sum(hs)*w[t]==Q*D,'exact mass')
        req(all(a>=b>=0 for a,b in zip(hs,hs[1:])), 'down')
        num=w[t]*sum(a*a for a in hs)
        req(num%D==0,'integer energy')
        h.append(hs); E.append(num//D)
        req(0<=E[t]<=Q*hs[0]<=Q*Q,'energy and peak')
        if t:
            req(hs[0]<=h[t-1][0], 'peak monotonicity')
        if t<L:
            m=ms[t]; counts=[z for i in range(0,len(counts),m) for z in [sum(counts[i:i+m])]*2]
    blocks=long=rows=0
    for e in range(L+1):
        M=h[e][0]
        req(M>0 and (e+1)*M*M<=3456*Q*Q,'peak decay')
        N=2*Q//M+1
        req(2*Q<=N*M<=3*Q,'radius')
        for s in range(e+1):
            if h[s][0]>2*M: continue
            ell=e-s; blocks+=1
            if ell>2*N:
                long+=1; A=0
                for t in range(s,e-N):
                    k=N*D//w[t]
                    y=h[t][k] if k<len(h[t]) else 0
                    req(N*y<=Q,'near height')
                    req(2*(h[t][0]-y)>=M,'row mass')
                    req(N<2**(e-t),'deadline')
                    A+=h[t][0]-y; rows+=1
                req(ell*M<=4*A,'source supply')
                req(A*A<=12*N*ell*(E[s]-E[e]),'global charge')
            req(ell*M*M<=1152*Q*Q,'comparable block')
    return blocks,long,rows

def reverse_schedule(p,j):
    a=p**j; k=(a-1).bit_length(); z=a; ws=[]
    for i in range(1,k+1):
        while z>1 and 2**i*(z//p)>=a:z//=p
        ws.append(z)
    return [u//v for u,v in zip(ws,ws[1:])][::-1]

def main():
    schedules=blocks=long=rows=0
    for ms in [s for l in range(6) for s in product((1,3,5),repeat=l)]+[reverse_schedule(p,j) for p in (3,5,7) for j in (2,4,8,16,32,64)]:
        b,c,r=profile(ms); schedules+=1; blocks+=b; long+=c; rows+=r
    print(f'PASS: {schedules} exact profiles; {blocks} comparable blocks; {long} long-block charges; {rows} near-origin rows')
if __name__=='__main__': main()

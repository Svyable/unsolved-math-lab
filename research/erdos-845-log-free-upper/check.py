from fractions import Fraction as F
from itertools import product
from collections import defaultdict

def require(b, tag):
    if not b: raise AssertionError(tag)

def valuation(n):
    return (n & -n).bit_length()-1

def check_sequence(ms, w):
    counts=[1]; ws=[w]; jumps=[]; energies=[]; maxima=[]
    for t in range(len(ms)+1):
        require(w>=1, ('mesh', t,w))
        require(sum(counts)==2**t, 'mass')
        require(all(a>=b for a,b in zip(counts,counts[1:])), 'monotone')
        d=[F(x,2**t)/w for x in counts]
        js={w*n:d[n-1]-(d[n] if n<len(d) else 0) for n in range(1,len(d)+1) if d[n-1]>(d[n] if n<len(d) else 0)}
        jumps.append(js); energies.append(w*sum(x*x for x in d)); maxima.append(d[0])
        require(maxima[-1]**2*(t+1)<=48**2, 'sharp max bound')
        if t==len(ms): break
        m=ms[t]
        counts=[z for i in range(0,len(counts),m) for z in [sum(counts[i:i+m])]*2]
        w=w*m/2; ws.append(w)
    active_total=0; charges=0
    for t,m in enumerate(ms):
        active={x:d for x,d in jumps[t].items() if (x/ws[t]).numerator%m!=0}
        require(energies[t]-energies[t+1]>=ws[t]*sum(d*d for d in active.values())/2, 'energy')
        active_total+=len(active)
        for x,d in jumps[t].items():
            if x not in active:
                require(jumps[t+1].get(x,0)>=d, 'persistence')
    L=len(ms)
    for s,e in {(0,L),(L//2,L),(0,L//2)}:
        if s>=e: continue
        M=maxima[e]; R=2/M; N=R.numerator//R.denominator; delay=N.bit_length(); ell=e-s
        charged=defaultdict(F); mult=defaultdict(int); retained=F(0)
        for t in range(s,max(s,e-delay)):
            grad=sum(d for x,d in jumps[t].items() if x<=R)
            require(grad>=M/2,'near origin mass')
            for x,d in jumps[t].items():
                if x>R: continue
                u=t
                while u<e and (x/ws[u]).numerator%ms[u]==0:
                    require((x/ws[u]).denominator==1,'grid alignment')
                    u+=1
                require(u<e, 'charge deadline')
                require(jumps[u][x]>=d, 'charge mass')
                n=(x/ws[u]); require(n.denominator==1 and u-t<=valuation(n.numerator),'delay valuation')
                charged[u,x]+=d; mult[u,x]+=1; retained+=d; charges+=1
        A=sum(charged.values()); Q=F(0); D=F(0)
        for (u,x),d in charged.items():
            n=int(x/ws[u]); weight=1+valuation(n)
            require(mult[u,x]<=weight and d<=weight*jumps[u][x], 'multiplicity')
            Q+=weight*weight; D+=jumps[u][x]**2
        require(A==retained and Q<=6*ell*R and D<=2*(energies[s]-energies[e]), 'weighted budget')
        require(A*A<=Q*D, 'cauchy')
        if maxima[s]<=2*M: require(ell*M*M<=768,'comparable block estimate')
    return active_total,charges

def reverse_schedule(p,j):
    a=p**j; k=(a-1).bit_length(); exps=[]; z=a
    for i in range(1,k+1):
        while z>1 and (1<<i)*(z//p)>=a: z//=p
        exps.append(z)
    ms=[a//b for a,b in zip(exps,exps[1:])]
    return ms[::-1], F((1<<k)*exps[-1],a)

def main():
    cnt=active=charges=0
    for p,j in product([3,5,7],[2,4,8,16,32,64]):
        ms,w=reverse_schedule(p,j); a,c=check_sequence(ms,w); cnt+=1;active+=a;charges+=c
    for ms in product([1,3,5], repeat=5):
        w=F(1); lo=w
        for m in ms: w=w*m/2; lo=min(lo,w)
        a,c=check_sequence(ms,1/lo); cnt+=1;active+=a;charges+=c
    for N in range(1,5001):
        b=sum((2*r+1)*(N>>r) for r in range(N.bit_length()))
        require(b<=6*N,('dyadic budget',N))
        if N<=256: require(b==sum((valuation(n)+1)**2 for n in range(1,N+1)),'dyadic identity')
    print(f'PASS: {cnt} grid schedules; {active} active boundary events; {charges} charged atom occurrences; 5000 dyadic budgets.')
if __name__=='__main__': main()

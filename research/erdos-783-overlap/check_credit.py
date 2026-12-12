"""Independent rational replay: actual divisor credits and exact repair optimum."""
from itertools import combinations
from fractions import Fraction as F
from math import gcd
def require(x,msg):
    if not x: raise RuntimeError(msg)
def replay(N,A):
    r=[sum(m%a==0 for a in A) for m in range(1,N+1)]
    pairs=list(combinations(A,2))
    credit={(a,b):sum((F(2,r[m-1]) for m in range(1,N+1) if m%a==m%b==0),F()) for a,b in pairs}
    S=sum(max(t-1,0) for t in r)
    require(sum(credit.values(),F())==S,'credit conservation')
    E=sum((F(1,a*b) for a,b in pairs if a*b<=N),F())
    local=all(F(N+1,a*b)<=2*credit[a,b] for a,b in pairs if a*b<=N)
    def repair(A):
        if not A:return ()
        a,b=min(A),max(A)
        if a*b>N:return (*repair(tuple(x for x in A if x!=b)),b)
        rest=tuple(x for x in A if x!=a)
        keep=repair(rest)
        cost=lambda B:sum((F(1,x) for x in A if x not in B),F())
        return min((keep,(a,)),key=cost)
    B=repair(A)
    require(all(a*b>N for a,b in combinations(B,2)),'separation')
    cost=sum((F(1,a) for a in A if a not in B),F())
    optimum=min(sum((F(1,a) for a in A if a not in C),F()) for k in range(len(A)+1)
        for C in combinations(A,k) if all(a*b>N for a,b in combinations(C,2)))
    require(cost==optimum and cost*cost<=2*E,'threshold recursion')
    if local:require((N+1)*cost*cost<=4*S,'sharp local bound')
    cop=all(gcd(a,b)==1 for a,b in pairs)
    if cop and max(r,default=0)<=2:require(local,'automatic no-triple certificate')
    return local,max(r,default=0),S,credit
def main():
    count=local=triples=0
    for N in range(1,41):
        for k in range(5):
            for A in combinations(range(1,10),k):
                v,r,_,_=replay(N,A);count+=1;local+=v;triples+=v and r>=3
    A=(2,3,5); N=30
    yes,r,S,c=replay(N,A)
    require(sum((F(1,a) for a in A if a*a<=N),F())==F(31,30) and yes and r==3,'strictly new domain')
    require(S==9 and c[2,3]==F(14,3) and c[2,5]==F(8,3) and c[3,5]==F(5,3),'exact triple fixture')
    no,_,_,_=replay(8,(1,2,3))
    require(not no,'local premise is not automatic')
    allocation={2:{(1,2):1},4:{(1,2):1},8:{(1,2):1},
                3:{(1,3):1},6:{(1,3):1,(2,3):1}}
    for m,flows in allocation.items():
        require(all(v>=0 and m%a==m%b==0 for (a,b),v in flows.items()),'allocation support')
        require(sum(flows.values())<=sum(m%a==0 for a in (1,2,3))-1,'allocation capacity')
    for a,b in combinations((1,2,3),2):
        require(sum(f.get((a,b),0) for f in allocation.values())>=F(9,2*a*b),'allocation demand')
    for N in range(1,41):
        A=(2,3,5)
        r=[sum(m%a==0 for a in A) for m in range(1,N+1)]
        P=[p for p in combinations(A,2) if p[0]*p[1]<=N]
        local,_,_,_=replay(N,A)
        if local:
            for k in range(len(P)+1):
                for T in combinations(P,k):
                    demand=sum((F(N+1,2*a*b) for a,b in T),F())
                    capacity=sum(max(r[m-1]-1,0) for m in range(1,N+1)
                        if any(m%a==m%b==0 for a,b in T))
                    require(demand<=capacity,'complete occurrence cut')
    require(replay(11,(2,3))[0] and F(12,6)==2*replay(11,(2,3))[3][2,3],'sharp floor endpoint')
    print('PASS',count,'finite families;',local,'local certificates;',triples,'with triple overlaps')
    print('PASS 30,{2,3,5}: small reciprocal mass 31/30, triple at 30; exact credit and repair')
if __name__=='__main__':main()

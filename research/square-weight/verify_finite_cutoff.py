#!/usr/bin/env python3
"""Exact finite-quotient cutoff replay. Standard library only."""
from itertools import permutations, product
H=((0,1),(1,1),(0,1),(1,1),(0,1),(1,3),(0,2),(1,4),(0,2))
ORDERS=(3,5)
def delta(h):
    return tuple((i,-e % ORDERS[i]) for i,e in reversed(h))+tuple((i,-e % ORDERS[i]) for i,e in h)
def alt(n):
    I=tuple(range(n))
    G=[a for a in permutations(I) if sum(a[i]>a[j] for i in range(n) for j in range(i+1,n))%2==0]
    return G,I,lambda a,b:tuple(a[b[i]] for i in range(n)),lambda a:tuple(a.index(i) for i in range(n))
def psl(p):
    def canon(a):return min(a,tuple(-x%p for x in a))
    def mul(A,B):
        a,b,c,d=A;e,f,g,h=B
        return canon(((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p))
    G=sorted({canon((a,b,c,d)) for a,b,c,d in product(range(p),repeat=4) if (a*d-b*c)%p==1})
    return G,canon((1,0,0,1)),mul,lambda a:canon((a[3],-a[1]%p,-a[2]%p,a[0]))
def gf_mul(a,b):
    out=0
    while b:
        if b&1:out^=a
        a<<=1
        if a&16:a^=19
        b>>=1
    return out
F=[[gf_mul(a,b) for b in range(16)] for a in range(16)]
def sl16():
    def mul(A,B):
        a,b,c,d=A;e,f,g,h=B
        return (F[a][e]^F[b][g],F[a][f]^F[b][h],F[c][e]^F[d][g],F[c][f]^F[d][h])
    G=[(a,b,c,d) for a,b,c,d in product(range(16),repeat=4) if F[a][d]^F[b][c]==1]
    return G,(1,0,0,1),mul,lambda a:(a[3],a[1],a[2],a[0])
def f25add(a,b):return (a%5+b%5)%5+5*((a//5+b//5)%5)
def f25mul(a,b):return (a%5*(b%5)+2*(a//5)*(b//5))%5+5*((a%5*(b//5)+a//5*(b%5))%5)
def f25neg(a):return (-a%5)+5*(-(a//5)%5)
def psl25():
    A=[[f25add(a,b) for b in range(25)] for a in range(25)]
    M=[[f25mul(a,b) for b in range(25)] for a in range(25)]
    N=[f25neg(a) for a in range(25)]
    assert all(any(M[a][b]==1 for b in range(1,25)) for a in range(1,25))
    def canon(a):return min(a,tuple(N[x] for x in a))
    def mul(U,V):
        a,b,c,d=U;e,f,g,h=V
        return canon((A[M[a][e]][M[b][g]],A[M[a][f]][M[b][h]],A[M[c][e]][M[d][g]],A[M[c][f]][M[d][h]]))
    G=sorted({canon((a,b,c,d)) for a,b,c,d in product(range(25),repeat=4) if A[M[a][d]][N[M[b][c]]]==1})
    return G,canon((1,0,0,1)),mul,lambda a:canon((a[3],N[a[1]],N[a[2]],a[0]))
def mathieu11():
    I=tuple(range(11))
    def mul(a,b):return tuple(a[b[i]] for i in range(11))
    def cycles(*cs):
        a=list(I)
        for c in cs:
            for i,j in zip(c,c[1:]+c[:1]):a[i-1]=j-1
        return tuple(a)
    gens=[cycles(tuple(range(1,12))),cycles((3,7,11,8),(4,10,5,6))]
    G={I};queue=[I]
    for x in queue:
        for g in gens:
            y=mul(x,g)
            if y not in G:G.add(y);queue.append(y)
    assert len(G)==7920
    return sorted(G),I,mul,lambda a:tuple(a.index(i) for i in I)
def check(group,ident,mul,inv,h=H):
    def power(g,n):
        r=ident
        for _ in range(n):r=mul(r,g)
        return r
    opts=[[a for a in group if power(a,q)==ident] for q in ORDERS]
    seen=set();reps=[]
    for a in opts[0]:
        if a in seen:continue
        orbit={mul(mul(g,a),inv(g)) for g in group}
        assert a in orbit and orbit<=set(opts[0]);seen.update(orbit);reps.append(a)
    assert seen==set(opts[0])
    tested=0;witness=None;accepted=0
    for a,b in product(reps,opts[1]):
        powers=[[power(g,e) for e in range(q)] for g,q in zip((a,b),ORDERS)]
        r=ident
        for i,e in delta(h):r=mul(r,powers[i][e])
        tested+=1
        if mul(r,r)==ident and (a,b)!=(ident,ident):
            witness=(a,b);accepted+=1
    return len(group),[len(o) for o in opts],len(reps),tested,accepted,witness
def verify_mathieu_symmetry():
    G,I,mul,inv=mathieu11()
    def pw(g,n):
        r=I
        for _ in range(n):r=mul(r,g)
        return r
    A=[g for g in G if g!=I and pw(g,3)==I];B=[g for g in G if g!=I and pw(g,5)==I]
    a=A[0];assert len({mul(mul(g,a),inv(g)) for g in G})==len(A)
    Ts=[t for t in G if pw(t,2)==I and mul(mul(t,a),t)==inv(a)]
    accepted=[]
    for b in B:
        r=I
        for i,e in delta(H):r=mul(r,pw((a,b)[i],e))
        if pw(r,2)==I:accepted.append(b)
    assert len(accepted)==36 and len(Ts)==12
    assert not any(mul(mul(t,b),t)==inv(b) for b in accepted for t in Ts)
    b=accepted[-1];seen={I};queue=[I]
    for g in queue:
        for x in (a,b):
            y=mul(g,x)
            if y not in seen:seen.add(y);queue.append(y)
    assert len(seen)==7920
    print('M11 exact image order',len(seen),'symmetric accepted',0,'witness',(a,b))
if __name__=='__main__':
    assert [sum(e for j,e in H if j==i)%q for i,q in enumerate(ORDERS)]==[1,4]
    for name,g,size,count in [('A5',alt(5),60,50),('A6',alt(6),360,435),('PSL2(11)',psl(11),660,530),('A7',alt(7),2520,1515),('PSL2(19)',psl(19),3420,1370),('SL2(F16)',sl16(),4080,1090),('PSL2(F25)',psl25(),7800,1250)]:
        report=check(*g);print(name,report)
        assert report[0]==size and report[3]==count and report[-1] is None
    report=check(*mathieu11());print('M11',report)
    assert report[0]==7920 and report[3]==3170 and report[4]==36
    verify_mathieu_symmetry()

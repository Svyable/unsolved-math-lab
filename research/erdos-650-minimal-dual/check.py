#!/usr/bin/env python3
"""Exact independent checks; no solver and no assert-based validation."""
from itertools import combinations
from fractions import Fraction

def req(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def subsets(xs):
    xs=tuple(xs)
    for k in range(len(xs)+1):
        yield from (frozenset(t) for t in combinations(xs,k))

def union(t,S):
    return frozenset().union(*(t[a] for a in S))

def circuit(t,S):
    G=union(t,S)
    return len(G)<len(S) and all(len(union(t,T))>=len(T) for T in subsets(S) if T!=S)

def dual(t,S):
    G=union(t,S)
    return len(G)+1==len(S) and all(
        len({a for a in S if t[a]&U})>=len(U)+1
        for U in subsets(G) if U)

def main():
    graphs=circuits=cuts=0
    for m,n in ((1,1),(2,2),(3,3),(4,3)):
        S=frozenset(range(m))
        for mask in range(1<<(m*n)):
            t={a:frozenset(b for b in range(n) if mask>>(a*n+b)&1) for a in S}
            graphs+=1
            for T in subsets(S):
                c=circuit(t,T)
                req(c==dual(t,T),("duality",t,T))
                cuts+=1
                if c:
                    circuits+=1
                    G=union(t,T)
                    req(all(union(t,T-{a})==G for a in T),("erase",t,T))
                    req(all(sum(b in t[a] for a in T)>=2 for b in G),("two supports",t,T))
            if len(union(t,S))<len(S):
                req(any(circuit(t,T) for T in subsets(S)),("minimal exists",t))
    # Deficient but not minimal: the last mark has only one support.
    t={0:frozenset({0}),1:frozenset({0}),2:frozenset({1})}
    S=frozenset(t)
    req(len(union(t,S))<len(S) and not circuit(t,S) and not dual(t,S),"nonminimal control")
    # Two-support alone is weaker than every-subset surplus.
    t={0:frozenset({0,1}),1:frozenset({0,1}),2:frozenset({2}),3:frozenset({2})}
    S=frozenset(t)
    req(len(union(t,S))+1==len(S) and
        all(sum(b in t[a] for a in S)>=2 for b in union(t,S)) and
        not dual(t,S),"singleton-only control")
    windows=incidences=span=floors=0
    for N in range(1,10):
        for k in range(0,21):
            t={a:frozenset(b for b in range(k+1,k+3*N) if b%a==0) for a in range(1,N+1)}
            for a,G in t.items():
                u=k+N-(k+N)%a
                req(u in G and u+a in G and u<=k+N<u+a<=k+2*N,("cross",k,N,a))
                for b in G:
                    for c in G:
                        if b<=c:
                            req((c-b)%a==0 and (c-b)//a+1<=len(G),("span",k,N,a,b,c))
                            span+=1
            for S in subsets(t):
                G=union(t,S)
                windows+=1
                for a in S:
                    u=k+N-(k+N)%a
                    for b in G:
                        pred=any(b==u+j*a or u==b+j*a for j in range(len(G)))
                        req(pred==(b in t[a]),("track",k,N,a,b,G))
                        incidences+=1
            if k>=1:
                for r in (Fraction(0),Fraction(1,3),Fraction(2,3),Fraction(99,100)):
                    x=k+r
                    req(all(x<b<x+3*N for b in range(k+1,k+3*N)),("floor",k,N,x))
                    floors+=1
    req(t is not None,"run")
    req(set(b for b in range(7,24) if b%6==0)=={12,18},"strict endpoint")
    print("graphs",graphs,"row-subset dual checks",cuts,"minimal circuits",circuits)
    print("actual windows/subsets",windows,"exact linear incidences",incidences,
          "span checks",span,"floor inclusions",floors)
    print("nonminimal and singleton-only falsifiers passed")

if __name__=="__main__":
    main()

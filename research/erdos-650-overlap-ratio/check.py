#!/usr/bin/env python3
from itertools import combinations
from math import gcd,lcm,factorial
from functools import reduce
from collections import deque

def req(h,msg):
    if not h:
        raise ValueError(msg)

def subsets(xs):
    for s in range(1,len(xs)+1):
        yield from combinations(xs,s)

def main():
    instances=edges=paths=components=lattices=0
    for N in range(1,11):
        for k in range(21):
            marks={a:set(range((k//a+1)*a,k+3*N,a)) for a in range(1,N+1)}
            for S in subsets(tuple(marks)):
                G=set().union(*(marks[a] for a in S))
                B=len(G)-1
                F=factorial(B)
                adj={a:set() for a in S}
                for a,b in combinations(S,2):
                    U=sorted(marks[a]&marks[b])
                    if len(U)<2:
                        continue
                    edges+=1
                    adj[a].add(b);adj[b].add(a)
                    delta=U[1]-U[0]
                    i,j=delta//a,delta//b
                    req(delta%a==delta%b==0 and 0<i<=B and 0<j<=B,("edge",k,N,S,a,b))
                    req(F%i==F%j==0 and lcm(a,b)+2<=3*N,("capacity",k,N,S,a,b))
                seen=set()
                for a in S:
                    if a in seen:
                        continue
                    C={a};todo=deque([a])
                    while todo:
                        b=todo.popleft()
                        for c in adj[b]-C:
                            C.add(c);todo.append(c)
                    seen|=C
                    components+=1
                    g=reduce(gcd,C)
                    for root in C:
                        dist={root:0};todo=deque([root])
                        while todo:
                            b=todo.popleft()
                            for c in adj[b]-dist.keys():
                                dist[c]=dist[b]+1;todo.append(c)
                        L=max(dist.values())
                        for c,l in dist.items():
                            d=gcd(root,c)
                            req(max(root//d,c//d)<=B**l,("ratio",root,c,l,B))
                            req(F**l%(root//d)==F**l%(c//d)==0,("factorial",root,c,l,B))
                            paths+=1
                        req(F**L%(root//g)==0,("lattice",S,C,root,L))
                        lattices+=1
                instances+=1
    a=set(range(132,169,11));b=set(range(143,169,13))
    req(a&b=={143} and len(a|b)==5,"single overlap")
    req(not any(11*i==13*j for i in range(1,5) for j in range(1,5)),"one mark is insufficient")
    print("actual window/subsets",instances,"double edges",edges,"component paths",paths,
          "components",components,"normalized divisor checks",lattices)
if __name__=="__main__":
    main()

#!/usr/bin/env python3
"""Independent finite controls for the overlap repair theorem, not an asymptotic proof."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, prod
import json

def check(ok, msg):
    if not ok:
        raise ValueError(str(msg))

def mu(A):
    return sum((Q(1,a) for a in A), Q(0))

def excess(N,A):
    return Q(sum(max(0,sum(m%a==0 for a in A)-1) for m in range(1,N+1)),N)

def separated(N,A):
    return all(a*b>N for a,b in combinations(A,2))

def canonical(N,A):
    T=tuple(a for a in A if a*a<=N)
    H=tuple(a for a in A if a*a>N)
    choices=[H]+[tuple([d]+[b for b in H if d*b>N]) for d in T]
    costs=[mu(set(A)-set(B)) for B in choices]
    return min(costs),choices[costs.index(min(costs))]

def exact_optimum(N,A):
    best=mu(A)
    for bits in range(1<<len(A)):
        B=tuple(a for i,a in enumerate(A) if bits>>i&1)
        if separated(N,B):
            best=min(best,mu(set(A)-set(B)))
    return best

def run():
    counts={"families":0,"above_total_budget":0,"independent_optima":0,
            "boundary_pairs":0,"perturbation_pairs":0}
    def one(N,A):
        T=tuple(a for a in A if a*a<=N)
        H=tuple(a for a in A if a*a>N)
        D=excess(N,A)
        s=mu(T)
        e2=sum((Q(1,a*b) for a,b in combinations(T,2)),Q(0))
        e3=sum((Q(1,a*b*c) for a,b,c in combinations(T,3)),Q(0))
        Dt=excess(N,T)
        check(e2/2-e3<=Dt,("Bonferroni",N,A))
        check(3*e3<=s*e2,("moment-three",N,A))
        check(e2<=6*Dt,("moment-budget",N,A))
        cost,B=canonical(N,A)
        check(set(B)<=set(A) and separated(N,B),("geometry",N,A,B))
        check(D<=cost,("converse",N,A,D,cost))
        check(cost*cost<=18*D,("repair",N,A,D,cost))
        U=Q(sum(all(m%a for a in A) for m in range(1,N+1)),N)
        floor_loss=sum((Q(1,a)-Q(N//a,N) for a in A),Q(0))
        check(U-1+mu(A)==D+floor_loss,("union-defect",N,A))
        if T:
            d=min(T);w=Q(1,d);r=s-w
            C=tuple(b for b in H if d*b<=N);t=mu(C)
            check(s*r<=12*D and w*t<=2*D,("two-budgets",N,A))
            z=min(s,r+t)
            check(z*z<=18*D,("canonical-choice",N,A))
            # Stronger written additive bridge is a control, not a Lean-certified claim.
            check(s*r+6*w*t<=12*D,("additive-budget",N,A))
            check(23*z*z<=288*D,("joint-constant",N,A))
        counts["families"]+=1
        counts["above_total_budget"]+=mu(A)>1
        if N<=15:
            check(cost==exact_optimum(N,A),("independent-optimum",N,A))
            counts["independent_optima"]+=1

    for N in range(1,26):
        def visit(A,next_a,small_mass):
            one(N,A)
            for a in range(next_a,N+1):
                if all(gcd(a,b)==1 for b in A):
                    new=small_mass+(Q(1,a) if a*a<=N else 0)
                    if new<=1:
                        visit(A+(a,),a+1,new)
        visit((),2,Q(0))
    # Exact sharp-exponent family, independently compute multiplicity.
    for m in range(2,101):
        N=m*(m+1);A=(m,m+1)
        D=excess(N,A);cost,_=canonical(N,A)
        check(D==Q(1,N) and cost==Q(1,m+1),("sharp family",m))
        check(cost/D==m,("no-linear-constant",m))
        for offset in (-1,0,1):
            K=N+offset;C,_=canonical(K,A)
            check(C==exact_optimum(K,A),("product boundary",m,offset))
            counts["boundary_pairs"]+=1
        for K in (N-1,N+1):
            check(excess(K,A)<=canonical(K,A)[0],("perturbed endpoint",K,A))
            counts["perturbation_pairs"]+=1
    # Falsifier to deleting every small denominator.
    check(excess(4,(2,))==0 and mu((2,))>0,"pivot must survive")
    check(canonical(4,(2,))[0]==0,"singleton optimum")
    # Falsifier if pairwise coprimality is removed.
    check(separated(30,(6,10)) and excess(30,(6,10))==Q(1,30),"coprime hypothesis")
    # Boundaries: empty family, a unit, and denominators outside [1,N].
    for N,A in [(1,()),(1,(1,)),(2,(1,3)),(5,(7,11)),(10,(2,11,13))]:
        cost,B=canonical(N,A)
        check(separated(N,B) and cost*cost<=18*excess(N,A),("boundary",N,A))
    return counts

if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True))

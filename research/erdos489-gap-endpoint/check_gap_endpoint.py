"""Exact controls on the cutoff bridge, not a proof of a gap limit."""
from bisect import bisect_left,bisect_right
from itertools import accumulate,product
from math import isqrt

def require(test, name):
    if not test:
        raise ValueError(name)

def squarefree_sieve(n):
    blocked=bytearray(n+1)
    for k in range(2,isqrt(n)+1):
        for m in range(k*k,n+1,k*k):
            blocked[m]=1
    return [m for m in range(1,n+1) if not blocked[m]]

def verify_marks(marks, cap):
    gaps=[(b-a)**2 for a,b in zip(marks,marks[1:])]
    prefix=[0,*accumulate(gaps)]
    n=0
    for x in cap:
        i=bisect_left(marks[:-1],x)
        j=bisect_right(marks[1:],x)
        ids=[k for k,(a,b) in enumerate(zip(marks,marks[1:])) if a<x<b]
        require(len(ids)<=1 and prefix[i]==prefix[j]+sum(gaps[k] for k in ids),x)
        if x in marks:
            require(prefix[i]==prefix[j],("boundary",x))
        n+=1
    return n

def main():
    cases=verify_marks(squarefree_sieve(5000),range(0,5000))
    cases+=verify_marks([0,1,2,4,7,11,12],range(14))
    cases+=verify_marks([0,1,2,4,8,11,12],range(14))
    # Null/falsifier: dropping the uniform right-endpoint asymptotic allows
    # a macroscopic terminal difference. This is not a counterexample to
    # squarefree gaps or to the conditional normalization theorem.
    for a in (16,256,4096):
        require(a*a>3*(a+1),("geometric null",a))
        cases+=verify_marks([1,a,2*a,4*a],[a,a+1,2*a,2*a+1])
    pays=0; strong=0; weak=0
    for a,g,Q,C,E in product(range(1,17),range(1,19),range(1,6),range(10),range(7)):
        b=a+g
        for x in (a,(a+b)//2,b):
            if Q*g*g<=C*g+E*(a+b):
                require(Q*Q*g*g<=(2*(C+E))**2+4*Q*E*x,(a,x,b,Q,C,E))
                pays+=1
                strong+=2*(C+E)<=Q*g
                weak+=2*(C+E)>Q*g
    require(strong>0 and weak>0,"both proof branches")
    print(f"{cases} exact cutoff controls; {pays} endpoint-envelope controls ({strong} large-gap, {weak} small-gap).")

if __name__=="__main__":
    main()

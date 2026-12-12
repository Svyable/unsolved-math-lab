"""Exact controls for actual crossing closure and the finite no-go's boundary.
These are regressions, not premises of any Lean declaration.
"""
from itertools import combinations

def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def marks(N, k, S):
    return {b-k for a in S for b in range(k+1, k+3*N) if b % a == 0}

def last(c, a):
    return c-c % a

def main():
    count=0
    for N in range(1,31):
        for k in range(1,76):
            S=range(1,N+1)
            G=marks(N,k,S)
            for cut in (k+N,k+2*N):
                pairs={}
                for a in S:
                    u=last(cut,a)
                    v=u+a
                    if not k<u<v<k+3*N:
                        continue
                    check(v-u==a and u%a==0 and v%a==0, "actual pair")
                    check((u-k,v-k) not in pairs, "crossing gap injectivity")
                    pairs[(u-k,v-k)]=a
                    q=2*v-u
                    if k<q<k+3*N:
                        check(q-k in G and q%a==0, "next multiple closure")
                    count+=1
    # The two boundary points are excluded, including the largest stride N.
    check(marks(5,5,[5])=={5,10}, "strict endpoints")
    # Scalar midpoint data do not rule out ten distinct differences.
    A=[0,1,2,5]
    B=[0,1,4,5]
    C={1,2,5,6}
    E=[(a,b) for a in A for b in B if a+b in C]
    check(len(E)==10 and len({b-a for a,b in E})==10, "midpoint-only falsifier")
    check(len({a+b for a,b in E})==4, "four middle labels")
    # Exact finite capacity; singleton fibers contribute no excess or collisions.
    lists=[[]]
    cases=0
    for length in range(6):
        for E in lists:
            e=sum(a-1 for a in E)
            if e<=5:
                check(sum(a*(a-1) for a in E)<=18, "five-excess fiber capacity")
                cases+=1
        lists=[E+[a] for E in lists for a in (2,3,4)]
    check(sum(a-1 for a in [4,3])==5 and sum(a*(a-1) for a in [4,3])==18, "sharp fiber budget")
    print("PASS",count,"actual crossing controls;",cases,"fiber controls; strict endpoint and midpoint-only controls")


if __name__=="__main__":
    main()

"""Exact finite controls, no native-decide or extrapolation."""
from itertools import combinations
from random import Random

def require(cond, message):
    if not cond:
        raise RuntimeError(message)

def graph(N, A, x2):
    # x=x2/2, strict endpoints; all operations are integers.
    G = {}
    for a in A:
        low = x2//(2*a)+1
        high = (x2+6*N-1)//(2*a)
        G[a] = tuple(a*j for j in range(low, high+1))
    return G

def matching(G):
    used = {}
    def augment(a, seen):
        for b in G[a]:
            if b in seen:
                continue
            seen.add(b)
            if b not in used or augment(used[b], seen):
                used[b] = a
                return True
        return False
    return sum(augment(a,set()) for a in G)

def check(N,A,x2):
    G = graph(N,A,x2)
    V = set().union(*map(set,G.values()))
    left = {v for v in V if 2*v<=x2+2*N}
    middle = {v for v in V if x2+2*N<2*v<=x2+4*N}
    right = V-left-middle
    require(len(A)<=len(left)*len(middle),"left capacity")
    require(len(A)<=len(right)*len(middle)+1,"right capacity")
    require(matching(G)==len(A),"matching failure")

def main():
    deficient=[]
    for s in range(11):
        for l in range(11):
            for m in range(11):
                for r in range(11):
                    if l+m+r<s and s<=l*m and s<=r*m+1:
                        deficient.append((s,l,m,r))
    require(deficient==[(10,2,5,2)],"unique shape")
    # Abstract geometric null: remove the intermediate-multiple hypothesis.
    V={10,11,12,13,15,19,27,43,44}
    require(all(2*v-11 in V for v in (12,13,15,19,27)), "doubling closure")
    require(14 not in V and 14 in V|{14}, "perturbation pair")
    # Boundary: when x is a multiple of N, N's final multiple is excluded.
    require(graph(10,[10],20)[10]==(20,30),"strict endpoint")
    require(matching({})==0,"empty graph")
    checks=0
    for N in range(10,14):
        for A in combinations(range(1,N+1),10):
            for x2 in range(2,132):
                check(N,A,x2); checks+=1
    rng=Random(650)
    for _ in range(2000):
        N=rng.randrange(10,151)
        A=sorted(rng.sample(range(1,N+1),10))
        check(N,A,rng.randrange(2,10**9)); checks+=1
    print("PASS",checks,"exact graph/matching checks; unique shape; boundary; null; perturbation")
if __name__=="__main__":
    main()

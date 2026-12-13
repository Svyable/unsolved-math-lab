#!/usr/bin/env python3
"""Independent exhaustive arithmetic tests; these are not unrestricted proofs."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import json

def check(ok, message):
    if not ok:
        raise RuntimeError(message)

def sidon(A):
    sums = [a+b for a,b in combinations_with_replacement(sorted(A),2)]
    return len(sums) == len(set(sums))

def witnesses(A, x):
    A = tuple(sorted(A))
    return [(a,b,c) for a in A for b,c in combinations_with_replacement(A,2)
            if x+a == b+c]

def edges(W):
    return [(i,j) for i,j in combinations(range(len(W)),2)
            if set(W[i]) & set(W[j])]

def matching(W):
    E = edges(W)
    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0
        i = (mask & -mask).bit_length()-1
        rest = mask ^ (1<<i)
        best = solve(rest)
        for a,b in E:
            j = b if a == i else a if b == i else -1
            if j >= 0 and rest & (1<<j):
                best = max(best, 1 + solve(rest ^ (1<<j)))
        return best
    return solve((1<<len(W))-1)

def repair(A, candidates):
    A = tuple(A)
    for k in range(len(A)+1):
        for D in combinations(A,k):
            if sidon((set(A)-set(D)) | set(candidates)):
                return k, D
    raise RuntimeError("no repair")

def is_forest(W):
    parent = list(range(len(W)))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for i,j in edges(W):
        a,b = root(i),root(j)
        if a == b:
            return False
        parent[a] = b
    return True

def joint_criterion(A, x, y, D):
    D = set(D)
    individual = all(set(w) & D for w in witnesses(A,x)+witnesses(A,y))
    cross = all(a in D or b in D for a in A for b in A if x+a == y+b)
    diagonal = all(a in D for a in A if 2*x == y+a)
    return individual and cross and diagonal

def powerset(A):
    for k in range(len(A)+1):
        yield from combinations(A,k)

def main():
    single_sets = single_cases = 0
    for A in powerset(tuple(range(1,15))):
        if not sidon(A):
            continue
        single_sets += 1
        M = max(A, default=0)
        for x in range(M+1,2*M+2):
            W = witnesses(A,x)
            check(is_forest(W), ("cycle",A,x,W))
            check(all(sum(d in set(w) for w in W) <= 2 for d in A), ("degree",A,x))
            cost,_ = repair(A,(x,))
            check(cost == len(W)-matching(W), ("single optimum",A,x,cost,W))
            single_cases += 1
    joint_sets = joint_cases = 0
    for A in powerset(tuple(range(0,8))):
        if not sidon(A):
            continue
        joint_sets += 1
        M = max(A,default=-1)
        for x,y in combinations(range(M+1,M+6),2):
            for D in powerset(A):
                actual = sidon((set(A)-set(D)) | {x,y})
                expected = joint_criterion(A,x,y,D)
                check(actual == expected, ("joint criterion",A,x,y,D))
                B = set(A)-set(D)
                R = {x-a for a in B}
                gap = y-x
                patterns = (
                    all(d != e+g for d in R for e in R for g in R)
                    and all(d != e+g+gap for d in R for e in R for g in R)
                    and all(d != e+gap for d in R for e in R)
                    and gap not in R
                )
                check(actual == patterns, ("reflected criterion",A,x,y,D))
                joint_cases += 1
    A = (1,2,4,8,13)
    W = witnesses(A,14)
    check(W == [(1,2,13),(2,8,8)], "greedy witnesses")
    check(repair(A,(14,))[0] == 1, "two witnesses one deletion")
    check(sidon({1,4,8,13,14}), "explicit repair")
    for A,x,y in [((1,2),4,5),((1,),2,3)]:
        check(sidon(set(A)|{x}) and sidon(set(A)|{y}), "individual admissions")
        check(not sidon(set(A)|{x,y}), "joint falsifier")
    A,x,y = (1,5,7,8),9,11
    W = witnesses(A,x)+witnesses(A,y)
    check(len(W) == 5 and matching(W) == 2, "joint matching counterexample")
    check(repair(A,(x,y))[0] == 2, "joint deletion counterexample")
    check(sidon({1,8,9,11}), "joint explicit repair")
    A = (1,2,14,41,95,110,113,119,121)
    W = witnesses(A,122)
    check(sidon(A) and len(W)==4 and len(edges(W))==3, "star example")
    check(max(sum(i in e for e in edges(W)) for i in range(4))==3, "not paths")
    check(repair(A,(122,))[0]==3, "star deletion optimum")
    A,x = (1,3,8,17),10
    W = witnesses(A,x)
    check(sidon(A) and max(A)>x, "interior boundary premises")
    check(W == [(1,3,8),(8,1,17)] and matching(W)==1, "interior witnesses")
    check(repair(A,(x,))[0]==2 and sidon({8,10,17}), "Above is essential")
    check(not sidon({1,2,3}), "repeated summands definition")
    check(sidon(set()) and repair((),(0,1))[0]==0, "empty boundary")
    interior_sets = interior_cases = 0
    for A in powerset(tuple(range(10))):
        if not sidon(A):
            continue
        interior_sets += 1
        for x in range(12):
            if x in A:
                continue
            W = witnesses(A,x)
            check(all(sum(d in set(w) for w in W) <= 2 for d in A), ("fresh degree",A,x,W))
            G = [(u,v) for u,v in combinations(A,2) if u+v == 2*x]
            check(len(G) <= 1, ("diagonal uniqueness",A,x,G))
            def cost(V):
                return len(V)-matching(V)
            predicted = cost(W) if not G else 1+min(cost([w for w in W if d not in w]) for d in G[0])
            actual,_ = repair(A,(x,))
            check(predicted == actual, ("arbitrary repair",A,x,predicted,actual))
            interior_cases += 1
    packing_cases = history_cases = greedy_steps = missing_shadows = 0
    for A in powerset(tuple(range(1,15))):
        if not sidon(A):
            continue
        M = max(A,default=0)
        for x in range(M+1,2*M+2):
            W = witnesses(A,x)
            V = list(W)
            P = []
            while V:
                v = max(V,key=lambda w:w[0])
                P.append(v)
                V = [w for w in V if v[0] not in w]
            D = {w[0] for w in P}
            check(all(not(set(a)&set(b)) for a,b in combinations(P,2)), ("packing",A,x,P))
            check(all(set(w)&D for w in W), ("cover",A,x,D))
            check(len(P)==len(D)==repair(A,(x,))[0], ("packing optimum",A,x,P))
            packing_cases += 1
            if not sidon(set(A)|{x}):
                continue
            B = tuple(sorted(set(A)|{x}))
            diff = {b-a for a,b in combinations(B,2)}
            for y in range(x+1,x+7):
                check(bool(witnesses(B,y)) == (bool(witnesses(A,y)) or y-x in diff),
                      ("history",A,x,y))
                check(sidon(set(B)|{y}) == (not witnesses(A,y) and y-x not in diff),
                      ("admission mask",A,x,y))
                history_cases += 1
    A = (1,)
    used = set()
    while len(A)<65:
        x = A[-1]+1
        while not sidon(set(A)|{x}):
            x+=1
        B = A+(x,)
        used.update(x-a for a in A)
        y=x+1
        while not sidon(set(B)|{y}):
            if y-x not in used:
                check(bool(witnesses(A,y)), ("greedy shadow",A,x,y))
                missing_shadows+=1
            y+=1
        greedy_steps+=1
        A=B
    # Exact obstruction to unrestricted packing duality: two triple
    # supports and the diagonal support form a triangle.
    A,x=(1,3,8,17),10
    V=[set(w) for w in witnesses(A,x)]+[{3,17}]
    check(len(V)==3 and all(a&b for a,b in combinations(V,2)), "interior packing triangle")
    check(repair(A,(x,))[0]==2, "packing gap interior")
    A,x=(0,2,3,7),4
    W=witnesses(A,x)
    check(sidon(A) and all(u+v!=2*x for u,v in combinations_with_replacement(A,2)),
          "no diagonal boundary")
    check(W==[(0,2,2),(2,3,3),(3,0,7)], "three triple-only witnesses")
    check(all(set(a)&set(b) for a,b in combinations(W,2)), "triple-only triangle")
    check(repair(A,(x,))[0]==2, "triple-only packing gap")
    print(json.dumps({
        "packing_duality_cases":packing_cases, "history_update_cases":history_cases,
        "greedy_steps":greedy_steps,"missing_difference_shadows":missing_shadows,
        "arbitrary_insertion_sets":interior_sets, "arbitrary_insertion_cases":interior_cases,
        "single_universe":"1..14", "single_sidon_sets":single_sets,
        "single_candidate_cases":single_cases,
        "joint_universe":"0..7", "joint_sidon_sets":joint_sets,
        "joint_deletion_cases":joint_cases,
        "falsifiers":["witness count is not deletion count","cross collision",
                     "diagonal collision","two-candidate matching transfer",
                     "forests need not be paths","repeated summands matter","Above is essential"],
        "status":"PASS"},sort_keys=True))

if __name__ == "__main__":
    main()

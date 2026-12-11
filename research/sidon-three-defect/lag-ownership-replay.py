"""Exact finite rank-ownership and threshold-transport replay."""
from itertools import combinations, permutations
from fractions import Fraction as F

sets = checks = strict = 0
for n in range(2, 9):
    for tail in combinations(range(1, 19), n-1):
        A = (0,) + tail
        pairs = [(A[j]-A[i], j-i) for i in range(n) for j in range(i+1,n)]
        if len({d for d,_ in pairs}) != len(pairs):
            continue
        sets += 1
        D = {d for d,_ in pairs}
        for r in range(1, n):
            selected = {d for d,k in pairs if k<=r}
            count = r*n-r*(r+1)//2
            assert len(selected)==count
            cap = r*(r+1)//2*A[-1]
            actual = sum(selected)
            assert actual == sum(sum(A[-j:])-sum(A[:j]) for j in range(1,r+1))
            assert actual <= cap
            for T in range(0,A[-1]+2):
                prefix = sum(max(0,T-d) for d in D)
                cost = sum(max(0,d-T) if d in selected else max(0,T-d) for d in D)
                assert cost == actual - T*count + prefix
                assert cost <= cap - T*count + prefix
                checks += 1
                strict += cost < cap-T*count+prefix
for g in permutations(range(1,5)):
    two = [a+b for a,b in zip(g,g[1:])]
    assert len(set(g)|set(two)) < 7
# Exact integral of min(s,1) and s*min(s,1) to the threshold r+1/2.
for r in range(1,1001):
    T = F(r)+F(1,2)
    mass = F(1,2)+(T-1)
    moment = F(1,3)+(T*T-1)/2
    assert mass==r
    assert F(r*(r+1),2)-moment==F(1,24)
print(f"sidon_sets={sets} rank_threshold_checks={checks} strict_telescope={strict} rational_constants=1000")

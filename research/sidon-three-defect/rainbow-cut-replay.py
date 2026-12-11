"""Exact partition-capacity checks, independent of Lean."""
from itertools import combinations, permutations

def partitions(n):
    def rec(a):
        if len(a) == n:
            yield tuple(a)
        else:
            for k in range(max(a)+2):
                yield from rec(a+[k])
    yield from rec([0])

def colors(G, H, p):
    return {a+b for (i,a),(j,b) in combinations(enumerate(G),2)
            if p[i]!=p[j] and a+b in H}

# An ordinary Hamilton path exists; no rainbow Hamilton path does.
G=(1,2,3,4,7)
H={5,6,9,11}
p=(0,1,2,1,1)
assert colors(G,H,p)=={5}
assert len(set(p))==3
ordinary=[x for x in permutations(G) if all(a+b in H for a,b in zip(x,x[1:]))]
assert ordinary
assert not any(len({a+b for a,b in zip(x,x[1:])})==len(G)-1 for x in ordinary)

# Exhaust actual Sidon gap lists and partitions. Test the exact exception
# lower bound for arbitrary inexpensive palettes given by rank thresholds.
cases=checks=positive=0
for n in range(3,7):
    ps=list(partitions(n-1))
    for tail in combinations(range(1,19),n-1):
        A=(0,)+tail
        D=[b-a for a,b in combinations(A,2)]
        if len(set(D))!=len(D): continue
        gaps=tuple(b-a for a,b in zip(A,A[1:]))
        cases+=1
        for p in ps:
            q=len(set(p))
            cross=[a+b for i,(a,b) in enumerate(zip(gaps,gaps[1:])) if p[i]!=p[i+1]]
            assert len(set(cross))==len(cross)
            assert len(cross)>=q-1
            for T in (3,6,9,12,18):
                H={a+b for a,b in zip(gaps,gaps[1:]) if a+b<=T}
                allowed=colors(gaps,H,p)
                exc=sum(d not in allowed for d in cross)
                lb=max(0,q-1-len(allowed))
                assert exc>=lb
                checks+=1
                positive+=lb>0
print(f"sidon_sets={cases} partition_threshold_checks={checks} positive_exception_floors={positive}")
print(f"trap={G} palette=[5,6,9,11] ordinary_paths={len(ordinary)} crossing_colors=1 required=2")

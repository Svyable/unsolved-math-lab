"""Compare exact rainbow-cut lower bound with scalar palette counting.
This is finite testing of actual Sidon sets, not a saturation simulation.
"""
from itertools import combinations
from math import isqrt

def partitions(n):
    def rec(a):
        if len(a)==n:
            yield tuple(a)
        else:
            for k in range(max(a)+2):
                yield from rec(a+[k])
    yield from rec([0])

def distances(A):
    return {b-a for a,b in combinations(A,2)}

counts=dict(sets=0,cuts=0,thresholds=0,strict=0,positive_when_scalar_zero=0,integrated_strict=0)
witness=None
for n in range(5,8):
    for tail in combinations(range(1,26),n-1):
        A=(0,)+tail
        if len(distances(A))!=n*(n-1)//2:
            continue
        counts['sets']+=1
        # One or two marks in each endpoint cluster, at least three in middle.
        for l in (1,2):
            for r in (1,2):
                B=A[l:n-r]
                if len(B)<3: continue
                F=distances(A[:l])|distances(A[n-r:])
                G=tuple(b-a for a,b in zip(B,B[1:]))
                rank2=[a+b for a,b in zip(G,G[1:])]
                edges=[(i,j,a+b) for (i,a),(j,b) in combinations(enumerate(G),2)
                       if a+b not in F and a+b not in G]
                ps=list(partitions(len(G)))
                # Cut with actual candidate colors, not just actual rank-two labels.
                start=isqrt(25*(A[-1]+1))//2
                end=max(rank2)
                totals=[0,0]
                for t in range(start,end):
                    cheap=[(i,j,d) for i,j,d in edges if d<=t]
                    scalar=max(0,len(G)-1-len({d for i,j,d in cheap}))
                    delta=max(max(0,len(set(p))-1-len({d for i,j,d in cheap if p[i]!=p[j]})) for p in ps)
                    actual=sum(d>t for d in rank2)
                    assert scalar<=delta<=actual
                    totals[0]+=scalar; totals[1]+=delta
                    counts['thresholds']+=1
                    counts['strict']+=delta>scalar
                    counts['positive_when_scalar_zero']+=scalar==0 and delta>0
                    if scalar==0 and delta>0 and witness is None:
                        witness=(A,B,G,sorted(F),t,delta,actual)
                assert totals[0]<=totals[1]<=sum(max(0,d-start) for d in rank2)
                counts['integrated_strict']+=totals[1]>totals[0]
                counts['cuts']+=1
print(counts)
print("first_witness=",witness)

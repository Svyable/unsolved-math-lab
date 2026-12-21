from math import gcd
from itertools import combinations

fixtures = [
    (7, [0, 1, 3]), (13, [0, 1, 3, 9]), (21, [0, 1, 4, 14, 16]),
    (31, [0, 1, 3, 8, 12, 18]), (57, [0, 1, 3, 13, 32, 36, 43, 52]),
    (73, [1, 2, 4, 8, 16, 32, 64, 55, 37]),
]

def sidon(A):
    ds = [b-a for a,b in combinations(sorted(A),2)]
    return len(ds) == len(set(ds))

cores = cases = deletion_cases = valid = window_cases = 0
for v,base in fixtures:
    images = {tuple(sorted((u*a+c)%v for a in base))
              for u in range(1,v) if gcd(u,v)==1 for c in range(v)}
    for D in images:
        m=len(D); q=m-1; S=sum(D)
        table={(b-a)%v:(a,b) for a in D for b in D if a!=b}
        assert len(table)==v-1==m*(m-1)
        low=sum(sorted(D+D)[:m])
        cores+=1
        for H in range(1,v+1):
            counts=[sum((d-c)%v<H for d in D) for c in range(v)]
            assert sum((v*C-m*H)**2 for C in counts)==v*q*H*(v-H)
            window_cases+=1
        for x in range(v):
            if x in D:
                continue
            triples=[(y,*table[(y-x)%v]) for y in D]
            assert sorted(a for y,a,b in triples)==list(D)
            assert max(sum(b==d for y,a,b in triples) for d in D)<=2
            j=[(y+a-b-x)//v for y,a,b in triples]
            assert all(y+a-b-x==v*t and t in (-1,0,1)
                       for (y,a,b),t in zip(triples,j))
            bad=[(y,a,b) for (y,a,b),t in zip(triples,j) if t==0]
            assert all(abs(y-x)==abs(b-a) for y,a,b in bad)
            c=sum(d<x for d in D)
            lower=v*(m-2*c)-2*S+low+m*x
            assert v*len(bad)>=lower
            cases+=1
            # Exhaustive on smaller fixtures; bounded deletion sizes and complements on larger.
            sizes=range(m+1) if v<=31 else (0,1,2,m-2,m-1,m)
            for size in sizes:
                for subset in combinations(D,size):
                    K=set(subset); k=len(K)
                    removed=sum(bool(K.intersection(t)) for t in bad)
                    assert removed<=4*k
                    A=set(D)-K|{x}
                    if sidon(A):
                        assert removed==len(bad) and 4*v*k>=lower
                        valid+=1
                    deletion_cases+=1
print(dict(cores=cores,cases=cases,deletion_cases=deletion_cases,
           valid=valid,window_cases=window_cases))

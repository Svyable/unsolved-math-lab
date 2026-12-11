from itertools import combinations
from collections import Counter

def dif(A):
    ds=[b-a for a,b in combinations(sorted(A),2)]
    return set(ds),len(ds)==len(set(ds))

counts=Counter()
for v in (7,13):
    for mask in range(1<<v):
        A={x for x in range(v) if (mask>>x)&1}
        DA,ok=dif(A)
        if not ok: continue
        for h in range(1,(v-1)//2+1):
            for s in range(1,h+1):
                L={x for x in A if x<s}; R={x for x in A if x>=v-s}
                M=A-L-R
                cross=sum(0<abs(x-y)<=h for x in M for y in L|R)
                deg=max((sum(0<abs(x-y)<=h for y in M) for x in M),default=0)
                mm=sorted(M)
                for mask2 in range(1<<len(mm)):
                    P={x for i,x in enumerate(mm) if (mask2>>i)&1}
                    B=A-P;DB,_=dif(B)
                    holesA=h-sum(d in DA for d in range(1,h+1))
                    holesB=h-sum(d in DB for d in range(1,h+1))
                    Z=sum(d not in DB and v-d not in DB for d in range(1,h+1))
                    Dup=sum(d in DB and v-d in DB for d in range(1,h+1))
                    C=sum(v-d in DB for d in range(1,h+1))
                    assert holesA<=holesB<=holesA+len(P)*deg+cross
                    assert Z<=holesB and C-holesB<=Dup<=C
                    assert C<=len({x for x in B if x<h})*len({x for x in B if x>=v-h})
                    counts['trim']+=1
                    if h>=2*s-1:
                        assert C>=len(L)*len(R)
                        counts['seam']+=1
print(dict(counts))

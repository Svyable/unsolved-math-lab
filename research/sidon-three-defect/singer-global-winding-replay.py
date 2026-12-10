from itertools import combinations
from collections import Counter
from math import gcd

fixtures={7:[0,1,3],13:[0,1,3,9],21:[0,1,4,14,16],31:[0,1,3,8,12,18],57:[0,1,3,13,32,36,43,52],73:[1,2,4,8,16,32,64,55,37]}
counts=Counter()
for v,base in fixtures.items():
    images={tuple(sorted((a*d+c)%v for d in base)) for a in range(1,v) if gcd(a,v)==1 for c in range(v)}
    for D in images:
        m=len(D)
        table={(b-a)%v:(a,b) for a in D for b in D if a!=b}
        assert len(table)==v-1==m*(m-1)
        double=sorted(D+D)
        upper=[sum(D[m-p:]) for p in range(m+1)]
        lower=[sum(double[:p]) for p in range(m+1)]
        Dr=tuple(v-1-d for d in reversed(D))
        double_r=sorted(Dr+Dr)
        upper_r=[sum(Dr[m-p:]) for p in range(m+1)]
        lower_r=[sum(double_r[:p]) for p in range(m+1)]
        counts['cores']+=1
        for x in range(v):
            if x in D: continue
            triples=[(y,*table[(y-x)%v]) for y in D]
            winding={y:(y+a-b-x)//v for y,a,b in triples}
            assert all(y+a-b-x==v*winding[y] and abs(winding[y])<=1 and winding[a]==winding[y] for y,a,b in triples)
            for sign,up,lo,t in ((1,upper,lower,x),(-1,upper_r,lower_r,v-1-x)):
                p=sum(j==sign for j in winding.values())
                assert lo[p]+(v+t)*p<=2*up[p]
                counts['sign capacities']+=1
            P=max(p for p in range(m+1) if lower[p]+(v+x)*p<=2*upper[p])
            M=max(p for p in range(m+1) if lower_r[p]+(2*v-1-x)*p<=2*upper_r[p])
            bad=[(y,a,b) for y,a,b in triples if winding[y]==0]
            assert len(bad)>=max(0,m-P-M)
            counts['collision floors']+=1
            if v<=31:
                for k in range(m+1):
                    for removed in combinations(D,k):
                        S=set(removed)
                        A=sorted((set(D)-S)|{x})
                        diffs=[b-a for a,b in combinations(A,2)]
                        if len(diffs)==len(set(diffs)):
                            assert 4*k>=len(bad)>=max(0,m-P-M)
                            counts['valid repairs']+=1
print(dict(counts))

from random import Random
rng=Random(517)
near=Counter()
for v,base in fixtures.items():
    for mask in range(1,1<<len(base)):
        C=tuple(sorted(d for i,d in enumerate(base) if (mask>>i)&1))
        m=len(C)
        table={(b-a)%v:(a,b) for a in C for b in C if a!=b}
        assert len(table)==m*(m-1)
        missing=set(range(1,v))-table.keys()
        delta=len(missing)
        assert delta==v-1-m*(m-1)
        Cr=tuple(v-1-d for d in reversed(C))
        top=[sum(C[m-p:]) for p in range(m+1)]
        low=[sum(sorted(C+C)[:p]) for p in range(m+1)]
        topr=[sum(Cr[m-p:]) for p in range(m+1)]
        lowr=[sum(sorted(Cr+Cr)[:p]) for p in range(m+1)]
        floors={}
        for x in set(range(v))-set(C):
            represented=[(y,*table[(y-x)%v]) for y in C if (y-x)%v in table]
            js={y:(y+a-b-x)//v for y,a,b in represented}
            assert all(y+a-b-x==v*js[y] and abs(js[y])<=1 and js[a]==js[y] for y,a,b in represented)
            p=sum(j==1 for j in js.values()); n=sum(j==-1 for j in js.values())
            assert low[p]+(v+x)*p<=2*top[p]
            assert lowr[n]+(2*v-1-x)*n<=2*topr[n]
            P=max(p for p in range(m+1) if low[p]+(v+x)*p<=2*top[p])
            M=max(p for p in range(m+1) if lowr[p]+(2*v-1-x)*p<=2*topr[p])
            floors[x]=max(0,m-P-M)
            assert floors[x]<=m-len(js)+sum(j==0 for j in js.values())
            near['partial core insertions']+=1
        for _ in range(24):
            A={d for d in C if rng.randrange(3)}
            pool=list(set(range(v))-A); rng.shuffle(pool)
            for x in pool:
                ds=[b-a for a,b in combinations(sorted(A|{x}),2)]
                if len(ds)==len(set(ds)): A.add(x)
            B=A&set(C); E=A-set(C); k=m-len(B)
            if not E: continue
            used=[abs(x-y) for x in E for y in B if (y-x)%v in missing]
            assert len(used)==len(set(used)) and set(used)<=missing
            assert sum(floors[x] for x in E)<=4*k*len(E)+len(used)<=4*k*len(E)+delta
            near['partial core edit ledgers']+=1
print(dict(near))

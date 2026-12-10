from itertools import combinations
from collections import Counter
from random import Random

FIXTURES = [(7,[0,1,3]),(13,[0,1,3,9]),(21,[0,1,4,14,16]),(31,[0,1,3,8,12,18]),(57,[0,1,3,13,32,36,43,52]),(73,[1,2,4,8,16,32,64,55,37])]
rng = Random(92310)
counts = Counter()

def cyc(A, h, v):
    return [sum((x-t)%v<h for x in A) for t in range(v)]

def lin(A,h,v):
    return {t:sum(t<=x<t+h for x in A) for t in range(1-h,v)}

def sidon(A):
    ds=[y-x for x,y in combinations(sorted(A),2)]
    return len(ds)==len(set(ds))

for v, marks in FIXTURES:
    D=set(marks); m=len(D)
    assert Counter((x-y)%v for x in D for y in D if x!=y)==Counter(range(1,v))
    H=1
    while (2*H)**4<=v**3 and 2*H<=(v-1)//2: H*=2
    grid=[1<<j for j in range(H.bit_length())]
    for t in range(1,v):
        assert len(D&{(x+t)%v for x in D})==1
        counts['translate overlap']+=1
    W={h:[] for h in range(1,H+1)}
    for t in range(v):
        A={(x-t)%v for x in D}
        dif={y-x for x,y in combinations(sorted(A),2)}
        assert len(dif)==m*(m-1)//2
        for h in W:
            W[h].append(h-sum(d<=h for d in dif))
            counts['hole counts']+=1
    for h,ws in W.items():
        assert 2*sum(ws)==h*(h+1)
    # integer-scaled dyadic objective H * sum W(h)/h
    scores=[sum((H//h)*W[h][t] for h in grid) for t in range(v)]
    t=min(range(1,v),key=scores.__getitem__)
    assert (v-1)*scores[t]<=sum(scores)
    for h,ws in W.items():
        assert H*ws[t]<=2*h*scores[t]
        counts['simultaneous cut bound']+=1
    for _ in range(160):
        # Select a partial injective matching with bounded cyclic displacements.
        delta=rng.randrange((v-1)//2+1)
        source=list(D);rng.shuffle(source);source=source[:rng.randrange(m+1)]
        targets=set();matched=set()
        for d in source:
            cand=list({(d+i)%v for i in range(-delta,delta+1)}-targets)
            if cand:
                targets.add(rng.choice(cand));matched.add(d)
        h=rng.randint(1,v)
        diff=[a-b for a,b in zip(cyc(targets,h,v),cyc(matched,h,v))]
        assert sum(diff)==0
        L=2*delta+1
        short=cyc(D,L,v)
        assert all(abs(diff[t])<=short[(t-delta)%v]+short[(t+h-delta)%v] for t in range(v))
        assert sum(x*x for x in diff)<=4*(m*L+L*(L-1))
        counts['transport bounds']+=1
        # Arbitrary subset of D gives valid ordinary Sidon fixture.
        cut=rng.randrange(v)
        A={(x-cut)%v for x in D if rng.randrange(4)}
        assert sidon(A)
        # Partition into two endpoint subsets and middle.
        w=rng.randint(0,(v-1)//2)
        left={x for x in A if x<w}; right={x for x in A if x>=v-w}
        M=A-left-right
        h=rng.randint(1,v)
        x=lin(M,h,v); y=cyc(M,h,v)
        assert sum(y)==len(M)*h
        assert sum(a*a for a in y)==sum(a*a for a in x.values())+2*sum(x[t]*x[t-v] for t in range(v-h+1,v))
        forbidden={b-a for U in (left,right) for a,b in combinations(sorted(U),2)}
        upper=h*h+(len(M)-1)*h-2*sum(max(0,h-d) for d in forbidden)
        assert sum(a*a for a in x.values())<=upper
        counts['linear energy and cyclic seam']+=1
print(dict(counts))

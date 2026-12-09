"""LB-007: exact polygon-sphere family census in the color/nerve model.
Run python3 research/4d-topology/lb007_polygon_scan.py (without -O).
No external dependencies. See LB007-POLYGON-CENSUS.md for geometric scope.
"""
from lb_exact import *
from collections import defaultdict,Counter,deque
from fractions import Fraction as Fr
from itertools import product
H={0,63,64,127}
par=lambda x:x.bit_count()%2
q=lambda x:min(x^h for h in H)
cs=[q(c) for c in colors]
mono=[set() for _ in cs];cross=defaultdict(list)
for a,b in edges:
    if cs[a]==cs[b]:mono[a].add(b);mono[b].add(a)
    else:
        if cs[a]>cs[b]:a,b=b,a
        cross[cs[a],cs[b]].append((a,b))
comp={}
for i in range(120):
    if i in comp:continue
    todo=[i];comp[i]=i;size=0;degree=0
    while todo:
        j=todo.pop();size+=1;degree+=len(mono[j])
        for k in mono[j]:
            if k not in comp:comp[k]=i;todo.append(k)
    assert degree==2*(size-1)
assert len(set(comp.values()))==60
def path(a,b):
    if comp[a]!=comp[b]:return None
    prev={a:None};todo=deque([a])
    while todo:
        i=todo.popleft()
        if i==b:
            p=[]
            while i is not None:p.append(i);i=prev[i]
            return p[::-1]
        for j in sorted(mono[i]):
            if j not in prev:prev[j]=i;todo.append(j)
    raise AssertionError
def canon(seq):
    assert len(set(seq))==len(seq)
    j=seq.index(min(seq));seq=seq[j:]+seq[:j]
    return min(tuple(seq),tuple([seq[0]]+seq[:0:-1]))
rank2=set()
for es in cross.values():
    for (a,b),(c,d) in combinations(es,2):
        p=path(a,c);r=path(d,b)
        if p is None or r is None:continue
        seq=p+r
        if len(seq)>=3:rank2.add(canon(seq))
rank3=set()
for a,b,c in combinations(sorted(set(cs)),3):
    for (i,j),(k,l),(m,n) in product(cross.get((a,b),()),cross.get((b,c),()),cross.get((a,c),())):
        p=path(m,i);r=path(j,k);s=path(l,n)
        if None in (p,r,s):continue
        rank3.add(canon(p+r+s))
assert Counter(map(len,rank2))=={3:300,4:160,5:60,6:20}
assert Counter(map(len,rank3))=={3:900,4:1480,5:1480,6:920,7:320}
eindex={e:i for i,e in enumerate(edges)}
def reduce(a,basis):
    while a:
        i=min(a);v=a[i]
        if i not in basis:break
        for j,w in basis[i].items():
            a[j]=a.get(j,0)-v*w
            if not a[j]:del a[j]
    return a
bychar={}
for ch in range(128):
    if any(par(ch&h) for h in H):continue
    vs={i for i,c in enumerate(colors) if par(ch&c)};basis={}
    for a,b,c in tri:
        if not {a,b,c}<=vs:continue
        r=reduce({eindex[a,b]:Fr(1),eindex[b,c]:Fr(1),eindex[a,c]:Fr(-1)},basis)
        if r:
            v=r[min(r)];basis[min(r)]={i:w/v for i,w in r.items()}
    bychar[ch]=(vs,basis)
def chain(seq):
    return {eindex[tuple(sorted((a,b)))]:Fr(1 if a<b else -1) for a,b in zip(seq,seq[1:]+seq[:1])}
def hits(seq):
    return [ch for ch,(vs,basis) in bychar.items() if set(seq)<=vs and reduce(chain(seq),basis)]
for r,polys in [(2,rank2),(3,rank3)]:
    for seq in polys:
        assert len(span([*H,*(colors[i] for i in seq)]))==len(H)*2**r
        assert sum(cs[a]!=cs[b] for a,b in zip(seq,seq[1:]+seq[:1]))==r
        assert not hits(seq)
    print('rank',r,'polygons',len(polys),'all triangle-boundary tests zero')
# Positive control: a genuine graph cycle that survives exact reduction.
control=[1,0,59,58,57,56,55,54,53,52,2]
assert 3 in hits(control)
print('positive control: character 3 detects a nonzero graph cycle')

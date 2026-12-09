"""Exact spin-complement sign certificate. Python 3.10+, no dependencies.
Checks the finite model, not the geometric bridge by itself.
"""
from itertools import combinations,permutations,product
from collections import Counter
from lb_exact import edges, tet, colors, span, adj, tri, v, T, Z, O, P, U, neg
# Exact comparison with the standard 600-cell vertex set (scaled by 2).
standard=set()
for i in range(4):
    for sign in (T,neg(T)):
        standard.add(tuple(sign if j==i else Z for j in range(4)))
standard.update(product([O,neg(O)],repeat=4))
for perm in permutations(range(4)):
    if sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))%2!=1:
        continue
    for signs in product([1,-1],repeat=3):
        w=[Z]+[tuple(s*a for a in k) for s,k in zip(signs,[O,P,U])]
        standard.add(tuple(w[i] for i in perm))
assert standard==set(v)
H={0,63,64,127}
assert all((h&15).bit_count()%2==0 for h in H)
for I in tet:
    st=span(colors[i] for i in I)&H
    assert st in ({0},{0,64})
    if 64 in st:
        assert sum(colors[a]^colors[b]==64 for a,b in combinations(I,2))==1
genera=Counter()
for a,b in edges:
    if colors[a]^colors[b]!=64:continue
    S=span([colors[a],colors[b]]+[colors[j] for j in adj[a]&adj[b]])
    assert 63 not in S
    assert any((m&colors[a]).bit_count()%2==1 and (m&colors[b]).bit_count()%2==1 and all((m&colors[j]).bit_count()%2==0 for j in adj[a]&adj[b]) for m in range(128))
    genera[1+len(S)//32]+=128//len(span(list(S)+list(H)))
assert genera=={2:80,3:20}
MASK={1:0,2:0x22222222,4:0x06060606,8:0x00960096,
      17:0xaaaa,20:0x9696,34:0x55aa,40:0x5a5a,
      65:0,66:0x22222222,68:0x06060606,72:0x00960096,
      81:0xaaaa,84:0xf0f0,98:0x55aa,104:0x3c3c}
assert set(MASK)==set(colors)
def rep(x,S):return min(x^h for h in S)
def reps(S):return sorted({rep(x,S) for x in range(128)})
def key(i,x):return (colors[i],rep(x,span([colors[i],*H])))
E=[(i,x) for i in range(120) for x in reps(span([colors[i],*H]))]
assert len(E)==1920
assert len({key(i,x) for i,x in E})==256
assert sum((MASK[c]>>x)&1 for c,x in (key(i,x) for i,x in E))==840
square_words=[];bigons=0
for a,b in edges:
    S=span([colors[a],colors[b],*H]);branched=colors[a]^colors[b] in H
    assert len(S)==(8 if branched else 16)
    for x in reps(S):
        if branched:bigons+=1;continue
        square_words.append([key(a,x),key(b,x^colors[a]),key(a,x^colors[b]),key(b,x)])
assert len(square_words)==5280 and bigons==960
def check(mask):
    return sum(sum((mask[c]>>x)&1 for c,x in word)%2!=1 for word in square_words)
assert check(MASK)==0
c,x=square_words[0][0];mutant=MASK.copy();mutant[c]^=1<<x
assert check(mutant)==50
counts=[len(reps(H)),len(E),len(square_words)+bigons]
for faces in [tri,tet]:
    counts.append(sum(128//len(span([*(colors[i] for i in I),*H])) for I in faces))
assert counts==[32,1920,6240,6000,1800]
assert sum((-1)**i*n for i,n in enumerate(counts))==152
print('16 masks verified on 5280 regular squares; mutant fails 50.')

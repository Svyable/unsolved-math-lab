"""Replay a necessary branch sign constraint, not a geometric certificate.
Run alongside lb_exact.py. No solver or NumPy required.
"""
from lb_exact import adj, colors, edges, span, parity
SIGN='--++++--++----++--++++---++-+--+--++++--+--+-++---++++--+--+-++---++++----++++---++--++--++--++--++--++-+--+++----+++--+-++--++-+--+-+-++-+--++-+--++-+--+-+--++++---++-+--++--+-++-++-+++-+++-+++-+++-+'
assert len(SIGN)==200
signs=[1 if s=='+' else -1 for s in SIGN]
variables=[];edgevars={}
for a,b in edges:
    if colors[a]^colors[b]!=64:continue
    S=span([colors[a],colors[b]]+[colors[j] for j in adj[a]&adj[b]])
    assert len(S)%32==0
    remain=set(range(128));inds=[]
    while remain:
        x=min(remain);remain-={x^s for s in S};inds.append(len(variables));variables.append((a,b,x,1+len(S)//32))
    edgevars[a,b]=inds
assert len(edgevars)==60 and len(variables)==200
rows=[]
for m in range(128):
    vs={i for i,c in enumerate(colors) if not parity(m&c)}
    es=[(a,b) for a,b in edges if a in vs and b in vs]
    eligible={e for e in es if e in edgevars and not (adj[e[0]]&adj[e[1]]&vs)}
    gs={v:set() for v in vs}
    for a,b in es:
        if (a,b) not in eligible:gs[a].add(b);gs[b].add(a)
    rem=set(vs);comp={}
    while rem:
        a=rem.pop();todo=[a];comp[a]=a
        while todo:
            i=todo.pop();ns=gs[i]&rem;rem-=ns;todo.extend(ns)
            for j in ns:comp[j]=a
    mat={i:[0]*len(variables) for i in set(comp.values())}
    for a,b in eligible:
        if comp[a]==comp[b]:continue
        for j in edgevars[a,b]:
            _,_,x,g=variables[j];v=(-1)**parity((m^15)&x)*(g-1)
            mat[comp[a]][j]-=v;mat[comp[b]][j]+=v
    rows.extend(r for r in mat.values() if any(r))
assert len(rows)==158
assert sum(x!=0 for row in rows for x in row)==1400
def accepts(s):
    return len(s)==200 and all(x in (-1,1) for x in s) and all(sum(a*b for a,b in zip(row,s))==0 for row in rows)
assert accepts(signs)
assert not accepts([])
# A nonzero coefficient guarantees that flipping this sign violates a relation.
j=next(j for row in rows for j,a in enumerate(row) if a)
mutant=signs.copy();mutant[j]*=-1
assert not accepts(mutant)
print('200 signs satisfy all 158 reconstructed integer relations; geometric relation model unverified.')

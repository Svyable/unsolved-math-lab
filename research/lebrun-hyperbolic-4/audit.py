#!/usr/bin/env python3
"""Exact rational Betti audit for Lin--Martelli's 128-cell hyperbolic cover.

Run: python3 lin_martelli_120cell_audit.py
Sources: https://arxiv.org/html/2610.15698v1 Sections 2.1--2.4
         https://arxiv.org/abs/1311.7056 (induced-subcomplex formula)
Only the Python standard library is needed. H^2 eigenspace sizes are not
Seiberg--Witten invariants or obstructions to non-equivariant symplecticity.
"""
from collections import Counter
from itertools import combinations, product
from functools import reduce
from hashlib import sha256
from json import dumps

# A pair (a,b) encodes a+b*phi with phi^2=phi+1; each quaternion is stored doubled.
Z, U, I, P = (0,0), (1,0), (-1,0), (0,1)
Q, R = (-1,1), (1,-1)  # phi-1, 1-phi
def times(x,y):
    a,b=x; c,d=y
    return (a*c+b*d, a*d+b*c+b*d)

def qmul(x,y):
    # Hamilton's multiplication table, signed output coordinate (1-based).
    table=((1,2,3,4),(2,-1,4,-3),(3,-4,-1,2),(4,3,-2,-1))
    out=[[0,0] for _ in range(4)]
    for i,j in product(range(4),repeat=2):
        k=table[i][j]
        for n,c in enumerate(times(x[i],y[j])):
            out[abs(k)-1][n]+=c if k>0 else -c
    assert all(n%2==0 for v in out for n in v)
    return tuple(tuple(n//2 for n in v) for v in out)

def dot(x,y):
    prods=list(map(times,x,y))
    return tuple(map(sum,zip(*prods)))

def make_graph():
    one=((2,0),Z,Z,Z)
    k=(Z,Z,Z,(2,0))
    p=(P,Q,U,Z)
    reps=[one,(P,U,Z,Q),(P,U,Z,R),(P,Z,Q,I),(P,R,U,Z),(P,Z,Q,U)]
    reps += [qmul(k,x) for x in reps]
    powers=[one]
    for _ in range(9): powers.append(qmul(powers[-1],p))
    vertices=[qmul(x,y) for x,y in product(reps,powers)]
    assert len(set(vertices))==120 and all(dot(v,v)==(4,0) for v in vertices)
    adj=[set() for _ in vertices]
    for i,j in combinations(range(120),2):
        if dot(vertices[i],vertices[j])==(0,2):
            adj[i].add(j); adj[j].add(i)
    colors=[]
    for i,j in product(range(12),range(10)):
        c=1<<(2*(i//6)+(j%2==0))
        if i%6 in (0,1,4): c ^= (1<<(4+(j%2==0)))
        if i%6 in (0,2): c ^= 64
        colors.append(c)
    return adj,colors

def f2_rank(xs):
    pivots={}
    for x in xs:
        while x:
            k=x.bit_length()
            if k not in pivots:
                pivots[k]=x; break
            x ^= pivots[k]
    return len(pivots)

def clique_layers(adj):
    # Simplices of the dual 600-cell boundary, i.e. graph cliques.
    layers=[[(i,) for i in range(len(adj))]]
    while layers[-1]:
        layers.append([s+(j,) for s in layers[-1]
                       for j in set.intersection(*(adj[v] for v in s))
                       if j>s[-1]])
    return layers[:-1]

def components(remaining,adj):
    remaining=set(remaining); n=0
    while remaining:
        stack=[remaining.pop()]; n+=1
        while stack:
            new=remaining & adj[stack.pop()]
            remaining-=new; stack.extend(new)
    return n

def orbit_graph(adj,colors,ids,mask):
    smaller=[set() for _ in range(max(ids)+1)]
    cc=[0]*len(smaller)
    for i,ci in enumerate(colors):
        ci &= mask
        k=ids[i]
        assert cc[k] in (0,ci)
        cc[k]=ci
        smaller[k].update(ids[j] for j in adj[i] if ids[j]!=k)
    return smaller,cc

def character_h1(adj,colors,m):
    active={i for i,c in enumerate(colors) if (c&m).bit_count()%2}
    assert active
    return components(active,adj)-1,active

def main():
    adj,colors=make_graph()
    assert {len(a) for a in adj}=={12}
    layers=clique_layers(adj)
    assert [len(x) for x in layers]==[120,720,1200,600]
    for layer in layers:
        for s in layer:
            assert f2_rank(colors[i] for i in s)==len(s)
    h1=[0]*8; euler=[0]*8; distribution=Counter()
    for m in range(1,128):
        n,active=character_h1(adj,colors,m)
        distribution[n]+=1
        h1[m>>4]+=n
        # Reduced Euler of the induced subcomplex, shifted by one.
        euler[m>>4]+=1-sum((-1)**k*sum(all(i in active for i in s)
                             for s in layer) for k,layer in enumerate(layers))
    euler[0]+=1  # empty character contributes H^0
    # Independent B1 check on the actual merged polyhedron P' and product.
    ring_group=(0,0,1,1,0,2)
    for dim,groups,expect_edges,expect_b1 in [
        (6,[30*(i//6)+10*ring_group[i%6]+j for i,j in product(range(12),range(10))],360,49),
        (4,[10*(i//6)+j for i,j in product(range(12),range(10))],120,16),
    ]:
        g,c=orbit_graph(adj,colors,groups,(1<<dim)-1)
        assert sum(map(len,g))//2==expect_edges
        assert sum(character_h1(g,c,m)[0] for m in range(1,1<<dim))==expect_b1
    assert h1==[16,15,15,3,1,0,0,1]
    assert sum(euler)==1088
    # The eight deck characters are self-dual and orientation preserving.
    h2=[e+2*b-2*(i==0) for i,(e,b) in enumerate(zip(euler,h1))]
    # Delete all wall colors with odd evaluation by a nonzero character.
    # The minimum size equals the minimum number of facet types that must be
    # removed before the chamber adjacency graph can become disconnected.
    cuts=[sum((c&m).bit_count()%2 for c in colors) for m in range(1,128)]
    assert all(f2_rank(colors[:i]+colors[i+1:])==7 for i in range(120))
    assert all((c&15).bit_count()==1 for c in colors)
    assert h2==[66,66,66,202,118,236,236,198]
    assert min(cuts)==30
    chosen_mask=cuts.index(30)+1
    surviving=[c for c in set(colors) if not ((chosen_mask&c).bit_count()%2)]
    assert f2_rank(surviving)==6  # witness of exact graph threshold
    # Both manifolds have signature zero: branched-cover formula + zero
    # branch self-intersections. The invariant pairing is twice the base's.
    signatures=[(n//2,n//2) for n in (sum(h2[:4]),sum(h2[4:]))]
    payload=dict(
        dual_f_vector=[len(x) for x in layers],
        colors_and_graph_sha256=sha256(dumps([colors,[sorted(a) for a in adj]]).encode()).hexdigest(),
        b1_character_histogram=dict(sorted(distribution.items())),
        b1_by_deck_character=h1, chi_by_deck_character=euler, b2_by_deck_character=h2,
        b1_cover=sum(h1), b1_intermediate=sum(h1[:4]), b1_product=h1[0],
        euler_cover=sum(euler), b2_cover=sum(h2),
        b2_invariant=sum(h2[:4]), b2_anti_invariant=sum(h2[4:]),
        signatures_under_final_involution=signatures,
        minimum_facet_types_to_disconnect_chamber_graph=min(cuts),
        disconnecting_character_witness=chosen_mask,
    )
    print(dumps(payload,indent=2))
if __name__=='__main__':
    main()

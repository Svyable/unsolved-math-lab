"""Exact certificate for the colour deck action, Lin–Martelli §2."""
from itertools import combinations

# Pairs represent a+b*phi; quaternion coordinates use denominator 2.
Z, O, F, I = (0,0), (1,0), (0,1), (-1,1)
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[0],-x[1])
def mul(x,y):
    a,b=x; c,d=y
    return (a*c+b*d,a*d+b*c+b*d)
def total(xs):
    r=Z
    for x in xs: r=add(r,x)
    return r
def dot(x,y): return total(mul(a,b) for a,b in zip(x,y))
def qmul(x,y):
    rows=((1,-2,-3,-4),(2,1,4,-3),(3,-4,1,2),(4,3,-2,1))
    raw=[total(mul(a,y[abs(k)-1]) if k>0 else neg(mul(a,y[-k-1]))
               for a,k in zip(x,row)) for row in rows]
    assert all(a%2==b%2==0 for a,b in raw)
    return tuple((a//2,b//2) for a,b in raw)
p=(F,I,O,Z)
qs=[((2,0),Z,Z,Z),(F,O,Z,I),(F,O,Z,neg(I)),(F,Z,I,neg(O)),
    (F,neg(I),O,Z),(F,Z,I,O), (Z,Z,Z,(2,0))]
qs += [qmul(qs[6],q) for q in qs[1:6]]
def data():
    coords=[]; colors=[]
    for q, offset, extra in zip(qs, [0]*6+[2]*6, [5,1,4,0,1,0]*2):
        for k in range(10):
            stripe=1-k%2
            colors.append((1<<(stripe+offset)) ^ ((16<<stripe) if extra&1 else 0)
                          ^ (64 if extra&4 else 0))
            coords.append(q)
            q=qmul(q,p)
    assert len(set(coords))==120 and all(dot(q,q)==(4,0) for q in coords)
    adj=[{j for j,r in enumerate(coords) if dot(q,r)==(0,2)} for q in coords]
    def extend(face):
        return sorted(set.intersection(*(adj[j] for j in face)) -
                      set(range(face[-1]+1)))
    edges=[(i,j) for i in range(120) for j in extend((i,))]
    tris=[e+(i,) for e in edges for i in extend(e)]
    tets=[t+(i,) for t in tris for i in extend(t)]
    assert (len(edges),len(tris),len(tets))==(720,1200,600)
    assert all(len(span(colors[i] for i in t))==16 for t in tets)
    return colors, adj, edges, tets

def span(xs):
    s={0}
    for x in xs: s |= {y^x for y in s}
    return frozenset(s)
def parity(x): return x.bit_count()%2
def maskxor(row,mask):
    a=0
    for i,c in enumerate(row):
        if mask>>i&1: a ^= c
    return a
CERTIFICATE = (
    (0,1,98,81,(34,66,2,34,2)),
    (0,19,98,17,(81,34,66,65,1)),
    (0,29,98,65,(81,17,66,2,1)),
    (1,21,81,65,(98,34,17,66,1)),
    (0,39,98,1,(81,65,2,34,17)),
    (1,31,81,1,(98,66,65,2,17)),
    (20,30,66,2,(98,81,65,1,4)),
)

def full_scan(colors, adj, edges, tets):
    rows = {tuple(sorted(colors[i] for i in t)) for t in tets}
    local_data = [[(s,maskxor(row,s)) for s in range(16) if not parity(s)] for row in rows]
    # Independently build signed chamber reachability by breadth-first search.
    ridge_data = set()
    for i,j in edges:
        a,b = colors[i],colors[j]
        gens = [a,b]+[128|colors[k] for k in adj[i]&adj[j]]
        seen, todo = {0}, [0]
        for x in todo:
            for g in gens:
                y=x^g
                if y not in seen: seen.add(y); todo.append(y)
        assert seen == span(gens)
        bad = frozenset(x^128 for x in seen if x&128 and not parity(x&15))
        ridge_data.add((a^b,bad))
    v = [x for x in range(128) if not parity(x&15)]
    groups = {frozenset({0})}
    expected = [(63,63,31),(651,527,47),(1395,435,2),(651,10,0),(63,0,0),(1,0,0)]
    for rank, want in enumerate(expected, 1):
        groups = {h | {x^y for y in h} for h in groups for x in v if x not in h}
        local = [h for h in groups if all(
            any(all(not parity(m&s) for s,x in face if x in h) for m in (3,5,9))
            for face in local_data)]
        survivors = [h for h in local if not any(f in h and h&bad for f,bad in ridge_data)]
        actual = len(groups), len(local), len(survivors)
        assert actual == want
        print(rank, *actual)
        if rank == 3:
            assert sorted(map(sorted,survivors)) == [
                [0,21,42,63,64,85,106,127],[0,21,42,63,79,90,101,112]]
            print("  candidate groups:",sorted(map(sorted,survivors)))

def main():
    colors, adj, edges, tets=data()
    ids=[(0,1,10,20),(0,1,10,50),(0,1,20,30)]
    rows=[tuple(colors[i] for i in t) for t in ids]
    assert all(t in tets for t in ids)
    assert rows==[(98,81,34,66),(98,81,34,2),(98,81,66,2)]
    assert not any(all(sum(parity(a&c) for c in row)==2 for row in rows) for a in range(128))
    assert all(len(adj[i]&adj[j])==5 for i,j in edges)
    W=span([16,35,64])
    forbidden=set()
    for i,j,a,b,other in CERTIFICATE:
        assert (i,j) in edges
        assert (colors[i],colors[j]) == (a,b)
        assert tuple(colors[k] for k in sorted(adj[i]&adj[j]))==other
        aug=span([a,b]+[128|c for c in other])
        if (i,j)!=(20,30):
            assert 128 in aug
            forbidden.add(a^b)
        else:
            assert a^b == 64 and {128^3^w for w in W} <= aug
    assert len(W)==8 and forbidden == W-{0,64}
    print("rank / total / vertex pass / vertex + ridge pass")
    full_scan(colors, adj, edges, tets)
if __name__=="__main__": main()

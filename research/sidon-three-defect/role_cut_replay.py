"""Independent integer replay of localized role cuts and actual Sidon repair."""
from itertools import combinations, combinations_with_replacement

def require(test, *context):
    if not test:
        raise AssertionError(context)

def subsets(xs):
    xs = tuple(xs)
    for k in range(len(xs)+1):
        yield from combinations(xs, k)

def sidon(A):
    sums = [a+b for a,b in combinations_with_replacement(sorted(A),2)]
    return len(sums) == len(set(sums))

def conflicts(A,x):
    return tuple((a,b,c) for a in A for b,c in
                 combinations_with_replacement(sorted(A),2) if x+a==b+c)

def reflected(A,x):
    return tuple((a,b) for a,b in combinations_with_replacement(sorted(A),2)
                 if a+b==2*x)

def hits(D,C):
    D = set(D)
    return all(D.intersection(c) for c in C)

def separated(C):
    return not ({a for a,b,c in C} & {v for a,b,c in C for v in (b,c)})

def matching(C):
    """Independent exact maximum matching on the ordinary overlap graph."""
    def rec(vertices):
        if not vertices:
            return 0
        i,*tail = vertices
        best = rec(tail)
        for j in tail:
            if set(C[i]).intersection(C[j]):
                best = max(best, 1+rec([k for k in tail if k!=j]))
        return best
    return rec(list(range(len(C))))

def cost(A,C):
    return next(len(D) for D in subsets(A) if hits(D,C))

# Positive control: two disjoint midpoint conflicts.
A=(0,1,5,8); x=2
C=conflicts(A,x)
require(sidon(A) and C==((0,1,1),(8,5,5)), A,C)
require(separated(C) and cost(A,C)==2 and not reflected(A,x), A,C)
# Falsifier: genuine triangle without reflected pair, including midpoints.
A=(0,2,3,7); x=4
C=conflicts(A,x)
require(sidon(A) and C==((0,2,2),(2,3,3),(3,0,7)), A,C)
require(not reflected(A,x) and all(set(c)&set(d) for c,d in combinations(C,2)), A,C)
require(cost(A,C)==2 and matching(C)==1 and not separated(C), A,C)
# The triangle also exists with three distinct points in each conflict.
A=(-13,4,9,100,104,113); x=0
C=conflicts(A,x)
require(sidon(A) and len(C)==3 and all(len(set(c))==3 for c in C),A,C)
require(not reflected(A,x) and all(set(c)&set(d) for c,d in combinations(C,2)),A,C)
# Strict boundary: no ordinary conflict, yet a reflected pair must be removed.
A=(0,2); x=1
require(sidon(A) and not conflicts(A,x) and reflected(A,x)==((0,2),),A)
require(not sidon((*A,x)) and sidon((0,x)),A)
# Two-way overlaps force a reflection, including repeated summands.
A=(0,1,3); x=2
C=conflicts(A,x)
require(sidon(A) and C==((0,1,1),(1,0,3)),A,C)
require(reflected(A,x)==((1,3),),A,C)

sets=holes=repairs=cuts=0
for A in subsets(range(11)):
    if not sidon(A):
        continue
    sets+=1
    DS=tuple(subsets(A))
    for x in range(-1,12):
        if x in A:
            continue
        holes+=1
        C=conflicts(A,x); R=reflected(A,x)
        require(len(R)<=1,A,x,R)
        require(len({c[0] for c in C})==len(C),A,x,C)
        for c,d in combinations(C,2):
            require(not set(c[1:])&set(d[1:]),A,x,c,d)
            if c[0] in d[1:] and d[0] in c[1:]:
                require(bool(R),A,x,c,d)
        for D in DS:
            surviving=set(A)-set(D)
            actual=sidon(surviving|{x})
            predicted=hits(D,C) and hits(D,R)
            require(actual==predicted,A,x,D,C,R)
            repairs+=1
        for local in subsets(C):
            t=cost(A,local)
            require((t==len(local))==separated(local),A,x,local,t)
            require(t==len(local)-matching(local),A,x,local,t)
            cuts+=1
print(f"PASS: {sets} genuine Sidon sets, {holes} insertion points, {repairs} repairs, {cuts} localized cuts.")

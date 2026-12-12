"""Independent exact replay of the signed hole/role bridge."""
from itertools import combinations, combinations_with_replacement

def need(ok, *ctx):
    if not ok:
        raise AssertionError(ctx)

def subsets(xs):
    xs=tuple(xs)
    for i in range(len(xs)+1):
        yield from combinations(xs,i)

def sidon(A):
    s=[a+b for a,b in combinations_with_replacement(sorted(A),2)]
    return len(s)==len(set(s))

def spectra(A):
    return ({a-b for a in A for b in A},
            {a+b for a,b in combinations_with_replacement(sorted(A),2)})

def conflicts(A,x):
    return [(a,b,c) for a in A for b,c in combinations_with_replacement(sorted(A),2)
            if x+a==b+c]

def profile(A,x):
    delta,sigma=spectra(A)
    return {a for a in A if x-a not in delta and x+a in sigma}

# Positive and reflection-only strict-boundary controls.
A=(0,1,5,8)
need(sidon(A) and profile(A,2)=={0,8},"two protected parents")
A=(0,2)
need(sidon(A) and not conflicts(A,1) and not profile(A,1) and not sidon((*A,1)),
     "reflection-only: no ordinary repair lower bound claims completeness")
need(0 in spectra((3,))[0],"zero difference occupied")
A=(0,1,4)
need(sidon(A) and 7 not in spectra(A)[0] and 7 not in spectra(A)[1],
     "missing lag alone does not make parent")

# Genuine homometric, not just translated or reflected, sets.
A=(0,1,4,10,12,17); B=(0,1,8,11,13,17)
need(sidon(A) and sidon(B) and spectra(A)[0]==spectra(B)[0],"homometric")
need(A!=B and tuple(sorted(17-a for a in A))!=B,"not reflection")
need(2 not in A and 2 not in B and 17 in A and 17 in B,"shared anchor/hole")
need(profile(A,2)==set() and profile(B,2)=={17},"same differences, different cut")
need(profile(A,3)=={17} and profile(B,3)==set(),"perturbation flips cut")

sets=holes=anchors=repairs=0
for A in subsets(range(12)):
    if not sidon(A):
        continue
    sets+=1
    delta,sigma=spectra(A)
    for x in range(-2,14):
        if x in A:
            continue
        holes+=1
        C=conflicts(A,x)
        P={a for a,b,c in C}
        S={v for a,b,c in C for v in (b,c)}
        h={a for a in A if x-a not in delta and x+a in sigma}
        need(P=={a for a in A if x+a in sigma},A,x,"parent iff sum")
        need(S=={a for a in A if x-a in delta},A,x,"child iff diff")
        need(P&S=={a for a in A if x+a in sigma and x-a in delta},A,x,"joint")
        need(h==P-S,A,x,"protected")
        need(len(P)==len(C),A,x,"unique parent")
        R=[set(c) for c in C if c[0] in h]
        need(len(R)==len(h) and all(not p&q for p,q in combinations(R,2)),A,x,"disjoint")
        for a in A:
            if x-a not in delta:
                need(a not in S and (a in P)==(2*a+(x-a) in sigma),A,x,a)
            anchors+=1
        for D in subsets(A):
            if sidon((set(A)-set(D))|{x}):
                need(len(D)>=len(h),A,x,D,h,"genuine repair lower bound")
                repairs+=1
print(f"PASS: {sets} genuine Sidon sets, {holes} insertion points, "
      f"{anchors} anchored checks, {repairs} genuine repairs.")

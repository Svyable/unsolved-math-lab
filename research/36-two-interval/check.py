#!/usr/bin/env python3
"""Independent finite-set regression for the all-N two-interval theorem."""
from collections import Counter
import json

def partition(a, b, x, y, z):
    A = set(range(x, x+a)) | set(range(x+a+y, x+a+y+b))
    B = set(range(a+b+x+y+z)) - A
    assert len(A) == a+b and len(B) == x+y+z
    return A, B

def correlations(A, B):
    return Counter(a-b for a in A for b in B)

def overlap(l, r, s, e):
    return max(0, min(r,e)-max(l,s))

def formula(a, b, x, y, z, t):
    aa = ((x,x+a),(x+a+y,x+a+y+b))
    bb = ((0,x),(x+a,x+a+y),(x+a+y+b,x+a+y+b+z))
    return sum(overlap(l,r,s+t,e+t) for l,r in aa for s,e in bb)

tuples = 0
for n in range(19):
    best = n
    for a in range(n+1):
        b = n-a
        for x in range(n+1):
            for y in range(n-x+1):
                z = n-x-y
                A,B = partition(a,b,x,y,z)
                C = correlations(A,B)
                peak = max(C.values(), default=0)
                assert peak >= (3*n+6)//7, (n,a,b,x,y,z,peak)
                best = min(best,peak)
                for t in {0,a,-a,-b,y,x+a+y,2*n+1,-2*n-1}:
                    assert C[t] == formula(a,b,x,y,z,t)
                    assert formula(a,b,x,y,z,t) == formula(b,a,z,y,x,-t)
                if n <= 6:
                    for t in range(-2*n-1,2*n+2):
                        assert C[t] == formula(a,b,x,y,z,t)
                if a <= b and 7*peak == 3*n:
                    assert (7*x,7*a,7*y,7*b,7*z) == (3*n,2*n,n,5*n,3*n)
                tuples += 1
    assert best == (3*n+6)//7, (n,best)

for n in range(201):
    m = (3*n+6)//7
    if 2*m <= n:
        y = n-2*m
        runs = (m-y,m+2*y,m,y,m)
    else:
        runs = (0,n,n//2,0,n-n//2)
    A,B = partition(*runs)
    assert max(correlations(A,B).values(), default=0) == m

A = set(range(5,8)) | set(range(9,13)) | set(range(14,19))
B = set(range(24))-A
assert len(A) == len(B) == 12
assert max(correlations(A,B).values()) == 5 < (3*12+6)//7
print(json.dumps({"status":"PASS","all_run_tuples_N_max":18,"run_tuples":tuples,
                  "construction_N_max":200,"three_interval_falsifier":{"N":12,"peak":5,"two_interval_bound":6},
                  "boundary_reflection_cardinality":True},sort_keys=True))

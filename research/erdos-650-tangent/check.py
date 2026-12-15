"""Exact finite controls for the integer-tangent refinement.
The Lean theorem is unconditional; this script is not one of its premises.
Run with python3 -O. Every check remains active when assertions are disabled.
"""
from itertools import combinations

def check(ok, reason):
    if not ok:
        raise RuntimeError(reason)

def tangent(c, b, l, r, q):
    return 2*q*c <= min(l, r)*(l*r-c) + q*(q+1)*b

def all_tangents(c, b, l, r):
    # For b >= 1 and q >= 2c, q(q+1)b >= 2qc.
    # Thus every possibly failing tangent is included in this finite range.
    if b == 0:
        return c == 0
    return all(tangent(c, b, l, r, q) for q in range(2*c+1))

def profiles():
    for g in range(13):
        for l in range(g+1):
            for r in range(g+1-l):
                m = g-l-r
                for t in (12, 13):
                    if 13 > l*m or t > m*r:
                        continue
                    if t != 13 and t > max(l-1, 0)*m:
                        continue
                    b = m-(13-t)
                    if b < 0:
                        continue
                    for i in range(m+1):
                        j = m-i
                        for c in range(l*r+1):
                            if 2*t > l*i+j*r+c:
                                continue
                            if t > l*i+c or t > j*r+c:
                                continue
                            if tangent(c, b, l, r, 2):
                                yield (13,t,l,m,r,i,j,c,b)

old = list(profiles())
new = [p for p in old if all_tangents(p[7],p[8],p[2],p[4])]
check(len(old) == 51 and len(new) == 39, "exact profile reduction")
check(not any(p[1:5] == (13,3,6,3) for p in new),
      "no-loss three-six-three excluded")
wall = (13,13,4,4,4,2,2,10,4)
check(wall in new, "thirteen remains open in this relaxation")
check(tangent(8,6,3,3,2) and not tangent(8,6,3,3,1),
      "q=1 strictly adds information")
check(tangent(11,2,5,4,1) and tangent(11,2,5,4,2)
      and not tangent(11,2,5,4,3), "q=3 strictly adds information")

# Integer-convexity identity, independently replayed around both equality points.
for q in range(21):
    for d in range(41):
        check((2*q+1)*d <= d*d+q*(q+1), "integer tangent")
        check(((2*q+1)*d == d*d+q*(q+1)) == (d == q or d == q+1),
              "integer equality boundary")

def replay(L, R, pairs):
    check(all(u in L and z in R and u < z and (u+z)%2 == 0
              for u,z in pairs), "geometric hypotheses")
    B = {(u+z)//2 for u,z in pairs}
    check(len({z-u for u,z in pairs}) == len(pairs), "distinct differences")
    for q in range(2*len(pairs)+1):
        check(tangent(len(pairs),len(B),len(L),len(R),q),
              "same-grid tangent")
    return B

# Positive example attains seven with three marks on each side and five midpoints.
L = {0,2,4}
R = {30,32,38}
S = {(2,32),(0,32),(0,38),(2,30),(2,38),(4,30),(4,38)}
check(len(S) == 7 and len(replay(L,R,S)) == 5, "sharp seven-point example")
for n in range(8):
    for T in combinations(sorted(S), n):
        replay(L,R,set(T))
replay(set(),set(),set())

# Delete the injectivity hypothesis: the full grid violates the asserted inequality.
badL = {0,2,4,6}
badR = {20,22,24,26}
bad = {(u,z) for u in badL for z in badR}
badB = {(u+z)//2 for u,z in bad}
check(len({z-u for u,z in bad}) < len(bad), "deleted hypothesis")
check(not tangent(len(bad),len(badB),len(badL),len(badR),2),
      "distinct-difference deletion must falsify conclusion")
print("PASS: 51 old profiles, 39 survivors, 128 positive subconfigurations,")
print("integer equality boundaries, empty boundary, q=1/q=3 perturbations,")
print("difference-injectivity falsifier, and all-tangent thirteen wall.")

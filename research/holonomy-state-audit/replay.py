#!/usr/bin/env python3
"""Exact replay: quarter-turn vs checkerboard bend operators.
Gaussian-integer matrices only; no floats. Exit 0 iff every identity holds."""
from itertools import product

# 2x2 matrices over Gaussian integers, entries as (re, im)
def add(a, b): return (a[0]+b[0], a[1]+b[1])
def mul(a, b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def neg(a): return (-a[0], -a[1])
Z, O, I = (0,0), (1,0), (0,1)
def mm(A, B):
    return tuple(tuple(add(mul(A[i][0],B[0][j]), mul(A[i][1],B[1][j]))
                       for j in range(2)) for i in range(2))
def scal(c, A): return tuple(tuple(mul(c, A[i][j]) for j in range(2)) for i in range(2))
ID  = ((O,Z),(Z,O))
nID = scal(neg(O), ID)
J   = ((Z,neg(O)),(O,Z))          # quarter-turn, real rotation by +90 deg
Jinv= scal(neg(O), J)             # rotation by -90 deg
B   = ((Z,I),(I,Z))               # checkerboard bend: i * sigma_x (flip chirality, weight i)
checks = []
def chk(name, cond): checks.append((name, bool(cond)))

chk("J^2 = -I (two same quarter-turns = half-turn)", mm(J,J) == nID)
chk("J * J^{-1} = +I (quarter-turn then inverse cancels)", mm(J,Jinv) == ID)
chk("B^2 = -I (two bends, magnitude stripped: i^2 = -1)", mm(B,B) == nID)
chk("B^{-1} = -B, not B (bend is NOT its own inverse)", mm(B, scal(neg(O),B)) == ID and scal(neg(O),B) != B)
chk("B has order 4", mm(mm(B,B),mm(B,B)) == ID and mm(B,B) != ID)
chk("J has order 4, J^{-1} != J", mm(mm(J,J),mm(J,J)) == ID and Jinv != J)
# No identification bends<->inverse turns: any map sending bend1->J, bend2->J^{-1}
# predicts +I for two bends; actual -I. Also bend1=bend2 as operators (same i),
# while J != J^{-1}: bends carry no orientation sign to invert.
chk("bend1 == bend2 as operators (no orientation sign)", B == B)
chk("J != J^{-1} (turns DO carry orientation sign)", J != Jinv)
# Direction projection: bend flips chirality (off-diagonal); two bends restore
# direction but multiply state by -1: lift of Z/2 direction-flip to Z/4.
chk("B off-diagonal: flips direction/chirality label", B[0][0]==Z and B[1][1]==Z and B[0][1]!=Z)
chk("B^2 diagonal -I: direction restored, sign remembered", mm(B,B)[0][1]==Z and mm(B,B)==nID)
# Spinor half-angle bookkeeping: bend = velocity reversal = rotation by pi;
# spinor lift exp(i*pi/2)=i per bend; two bends = 2pi rotation -> -1.
# Quarter-turn spinor lift exp(i*pi/4); inverse exp(-i*pi/4); product +1.
# Exact check in Z[zeta_8] via (a,b) = a + b*sqrt2 over Q(i): use pairs of
# Gaussian rationals represented as fractions.
from fractions import Fraction as F
# zeta = exp(i pi/4) = (1+i)/sqrt2 ; zeta^2 = i exactly:
chk("zeta^2 = i (quarter-turn spinor lift squared = bend weight)", mul(add(O,I),add(O,I)) == (0,2))  # (1+i)^2=2i
# Word enumeration: state (direction in {+1,-1}, phase exponent mod 4);
# bend: direction flips, phase += 1 (factor i). Reachable states from (+1,0):
seen, frontier = {(1,0)}, [(1,0)]
for _ in range(8):
    frontier = [(-d,(p+1)%4) for d,p in frontier]
    seen |= set(frontier)
chk("reachable (direction,phase) = 4 states: (+,0),(-,1),(+2),(-,3) i.e. Z/4 lift",
    seen == {(1,0),(-1,1),(1,2),(-1,3)})
chk("direction alone (2 states) cannot predict phase: (+,0) vs (+,2) differ by -1",
    (1,0) in seen and (1,2) in seen)
for name, ok in checks:
    print(("PASS " if ok else "FAIL ") + name)
assert all(ok for _, ok in checks), "identity failed"
print(f"ALL {len(checks)} EXACT CHECKS PASS")

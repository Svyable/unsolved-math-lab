"""Exact lower certificate for Kovalev Conjecture 6.1; no floating point."""
from fractions import Fraction as F
from math import isqrt

# k=5, c=7/250. Integrands A^(-3/2) B^(-5/2) and
# A^(-1/2) B^(-7/2), A=1+2t², B=1+7t²/625.
N = 512
U = 20
SCALE = 10**12
qden = 3 * N * N
anum_d = qden
bnum_d = 625 * qden
num1 = SCALE**2 * anum_d**3 * bnum_d**5
num2 = SCALE**2 * anum_d * bnum_d**7
s1 = s2 = 0
for j in range(U*N):
    qnum = 3*j*j + 3*j + 1
    a = qden + 2*qnum
    b = bnum_d + 7*qnum
    s1 += isqrt(num1 // (a**3 * b**5))
    s2 += isqrt(num2 // (a * b**7))
lo1, lo2 = F(s1, N*SCALE), F(s2, N*SCALE)
r, s = F(687518,1000000), F(1745003,1000000)
print(f"sums: {s1}, {s2}")
assert lo1 > r and lo2 > s

def quartic(u, v):
    c = F(7,250)
    return (u*u+c*v*v)**2 + 2*u**4 + (2*c*c/5)*v**4

margin = quartic(r,s) - F(355,113)**4/128
assert margin > 0, margin
print(f"exact quartic margin: {margin}")

"""Erdos #1103: exact count of admissible translation shifts when gluing a block onto a saturated set.

A = greedy prefix (saturated at every odd p <= 31).  B_m = first m terms of the greedy sequence
started from seed b_1 (default 3), computed here exactly.  For odd p, a shift t (mod p^2) is
admissible at p iff A u (t + B_m) has no two elements summing to 0 mod p^2; since A is saturated,
this holds iff t + R_p(B_m) is contained in R_p(A) (Lean: mem_iff_of_saturated). Mod 4 the shift is
forced (all elements agree mod 4).  Counts N_p(m) = #{t mod p^2 admissible}; once B_m is itself
saturated at p, N_p(m) <= 1 (Lean: glue_unique).  Pure integer arithmetic.
Usage: python3 glue_shifts.py g.txt [b1] [mmax]"""
import sys

def sqf(n):
    d = 2
    while d * d <= n:
        if n % (d * d) == 0: return False
        d += 1 if d == 2 else 2
    return True

A = [int(l.split()[1]) for l in open(sys.argv[1])]
b1 = int(sys.argv[2]) if len(sys.argv) > 2 else 3
mmax = int(sys.argv[3]) if len(sys.argv) > 3 else 40
B = [b1]; x = b1
while len(B) < mmax:
    x += 1
    if sqf(2 * x) and all(sqf(x + b) for b in B): B.append(x)
print("B (greedy from %d):" % b1, B[:12], "...", "max", B[-1])
P = [3, 5, 7, 11, 13]
RA = {p: set(a % (p * p) for a in A) for p in P}
print("saturation of A:", {p: (len(RA[p]), (p * p - 1) // 2) for p in P})
print("%4s " % "m" + " ".join("%14s" % ("p=%d N(r_B)" % p) for p in P) + "   prod N_p / prod p^2")
for m in list(range(1, 13)) + [16, 20, 24, 30, 40, mmax]:
    if m > mmax: continue
    row = []; num = 1; den = 1
    for p in P:
        q = p * p; RB = set(b % q for b in B[:m])
        N = sum(1 for t in range(q) if all((t + r) % q in RA[p] for r in RB))
        row.append("%9d(%3d)" % (N, len(RB))); num *= N; den *= q
    print("%4d " % m + " ".join("%14s" % s for s in row) + "   %d / %d" % (num, den))

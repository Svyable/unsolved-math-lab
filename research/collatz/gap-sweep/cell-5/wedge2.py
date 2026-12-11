"""Cell 5, Part 3: clean wedge with mixed classes, exit refinement, (2,1)-chain table, template census."""
from fractions import Fraction

def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1

def u0_of(r, h):
    mod = 2**(h+1)
    return ((1 + 2**h) * pow(3**(r-1), -1, mod)) % mod

# ---------- 3A. Clean wedge: odd-h m<n status ALL / NONE / MIXED ----------
print("=== 3A. Odd-h bridge: m<n status per (r,h) ===")
print("ALL = m<n for every u in class (class dead); NONE = m<n for no u (class lives);")
print("MIX(t) = m<n iff u > t: finitely many live lifts u0, u0+2^(h+1), ... <= t.")
for r in range(2, 11):
    cells = []
    for h in range(3, 22, 2):
        k = (h-2)//2
        cM = 3**(r+k) - 2**(r+h); rM = 3**(k+1) - 2**h
        u0 = u0_of(r, h)
        # m<n <=> cM*u < rM
        if cM < 0:
            # holds iff u > rM/cM (note rM/cM may be negative -> holds for all u>=1)
            if cM * u0 < rM:
                st = "ALL"
            else:
                # threshold: u > rM/cM ; live lifts are u0 + t*2^(h+1) <= floor(rM/cM)
                import math
                thr = rM / cM  # positive real; m<n iff u > thr
                live = []
                u = u0
                while u <= thr:
                    live.append(u); u += 2**(h+1)
                st = f"MIX(live u<={int(thr)}: {live})"
        elif cM > 0:
            # holds iff u < rM/cM; bounded -> check smallest
            if cM * u0 < rM:
                st = "SMALL-ONLY?"
            else:
                st = "NONE"
        else:
            st = "?"
        cells.append(f"h={h}:{st}")
    print(f"r={r}: " + " | ".join(cells))

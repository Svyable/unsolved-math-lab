"""Cell 5, Part 2: the survival wedge + residue census (NEW computations).

Setup (PP-0008, 6cce04f + 723090fa, replay-verified in Part 1):
  n = 2^r u - 1, u odd, r >= 2, g = v2(3^r u - 1) = 1.
  h = v2(3^(r-1) u - 1) >= 2, w = (3^(r-1) u - 1)/2^h (odd),
  k = floor((h-2)/2), m = 3^(k+1) w,
  y_k = 1 + 3^(k+1) 2^(h-1-2k) w = T^(r+1+2k)(n) (end of the (1,1)-run).
  h odd  -> meeting T^(r+2k+4)(n) = T(m);   n excluded as least origin iff m < n.
  h even -> exit y_k = 2m+1, climb s = v2(y_k+1) >= 2; if next block has g' >= 2,
            meeting with m; excluded iff m < n.  If g' = 1 the class recurses.

Exact linear-in-u forms (derived in the spec doc):
  m < n   <=> (3^(r+k) - 2^(r+h)) * u < 3^(k+1) - 2^h            ...(M)
  y_k < n <=> (3^(r+k) - 2^(r+2k+1)) * u < 3^(k+1) - 2^(2k+2)  ...(Y)
Both are strict linear inequalities in u over the class u = u0 mod 2^(h+1).
"""
from fractions import Fraction

def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1

def u0_of(r, h):
    """Least positive residue u with v2(3^(r-1) u - 1) = h (hence g=1)."""
    mod = 2**(h+1)
    return ((1 + 2**h) * pow(3**(r-1), -1, mod)) % mod

def holds_for_all_u(r, h, coef, rhs):
    """Does coef*u < rhs hold for every u in the class u = u0 mod 2^(h+1), u >= u0?
    coef != 0 always here (3^a = 2^b impossible for a,b >= 1)."""
    u0 = u0_of(r, h)
    if coef < 0:
        # LHS decreasing in u; worst case is smallest u.
        return coef * u0 < rhs
    else:
        # LHS increasing; holds only for u < rhs/coef; class is unbounded -> False.
        return False

def holds_for_some_large_u(r, h, coef, rhs):
    """Does coef*u < rhs hold for arbitrarily large u in the class?"""
    return coef < 0  # then eventually true; if coef > 0 eventually false

# ---------- 2A. The wedge table ----------
print("=== 2A. Survival wedge: per (r,h), does m<n hold for ALL u? does y_k<n hold for ALL u? ===")
print("r\\h : " + " ".join(f"{h:>2}" for h in range(2, 21)))
for r in range(2, 13):
    row = []
    for h in range(2, 21):
        k = (h-2)//2
        cM = 3**(r+k) - 2**(r+h); rM = 3**(k+1) - 2**h
        cY = 3**(r+k) - 2**(r+2*k+1); rY = 3**(k+1) - 2**(2*k+2)
        m_all = holds_for_all_u(r, h, cM, rM)
        y_all = holds_for_all_u(r, h, cY, rY)
        # survival of the (r,h)-class as a least-origin host:
        #  dead if y_all (forward descent) or (h odd and m_all) (bridge descent)
        #  even h: the g'=1 half always survives y-descent; g'>=2 half dies iff m_all
        if y_all:
            s = "D"   # dead by forward descent
        elif h % 2 == 1 and m_all:
            s = "d"   # dead by odd-h bridge
        elif h % 2 == 0 and m_all:
            s = "p"   # partial: g'>=2 half dead, g'=1 half lives
        else:
            s = "."   # lives (odd h: m>=n for large u; even h: both halves live pending exit)
        row.append(f"{s:>2}")
    print(f"r={r:>2} : " + " ".join(row))
print("D = dead (y_k<n for all u); d = dead (odd-h bridge m<n for all u);")
print("p = partial (even h, m<n: g'>=2 half dead, g'=1 half lives); . = lives")

# ---------- 2B. Exact wedge boundary ----------
print("\n=== 2B. For each r, the largest k (hence h) with y_k<n FAILING for large u ===")
print("i.e. survival needs k <= Kmax(r); h = 2k+2 or 2k+3.")
for r in range(2, 31):
    kmax = -1
    for k in range(0, 60):
        # y_k < n for large u iff 3^(r+k) - 2^(r+2k+1) < 0
        if 3**(r+k) - 2**(r+2*k+1) < 0:
            break
        kmax = k
    # exact check: is the boundary sharp, i.e. does the smallest-u check ever flip it?
    print(f"r={r:>2}: Kmax={kmax:>2}  (h_max even={2*kmax+2}, odd={2*kmax+3})"
          f"  ratio check: (3/2)^r={Fraction(3**r, 2**r)} vs 2*(4/3)^kmax={Fraction(2*4**kmax, 3**kmax)}")

# ---------- 2C. r=2 and r=3 exact frontier, brute-forced over u ----------
print("\n=== 2C. Brute-force frontier for r=2,3 (u odd, g=1, 3∤u) ===")
def T(n): return (3*n+1)//2 if n & 1 else n//2
def it(n, j):
    for _ in range(j): n = T(n)
    return n
def block(n):
    a = v2(n+1); u = (n+1) >> a
    return a, u, v2(3**a*u - 1)
for r in (2, 3):
    from collections import Counter
    cnt = Counter()
    for u in range(1, 200000, 2):
        if 3**r*u % 4 != 3:  # g != 1
            continue
        if u % 3 == 0:  # n = 2 mod 3, dead by inverse predecessor
            cnt['n=2mod3'] += 1
            continue
        n = 2**r*u - 1
        h = v2(3**(r-1)*u - 1)
        k = (h-2)//2; w = (3**(r-1)*u - 1)//2**h; m = 3**(k+1)*w
        y = it(n, r+1+2*k)
        assert y == 1 + 3**(k+1)*2**(h-1-2*k)*w
        if y < n:
            cnt['dead: y_k<n'] += 1
        elif h % 2 == 1:
            assert m < n, (r, u, h, m, n)  # odd h must die by bridge in this range?
            cnt['dead: odd-h bridge'] += 1
        else:
            # even h: exit y=2m+1, climb s, next g'
            s = v2(y+1); v = (y+1) >> s
            gp = v2(3**s*v - 1)
            if gp >= 2:
                cnt['even-h, gprime>=2, m<n' if m < n else 'even-h, gprime>=2, m>=n'] += 1
            else:
                cnt['LIVE: even-h, gprime=1'] += 1
    print(f"r={r}: {dict(cnt)}")

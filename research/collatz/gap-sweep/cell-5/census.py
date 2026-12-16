"""Cell 5, Part 5: joint census (orbit simulation + all certificates), (2,1)-chain H-table, template census."""
from collections import Counter

def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1

def T(n): return (3*n+1)//2 if n & 1 else n//2

# ---------- 5D. (2,1)-chain H-table (r=2): exact, symbolic ----------
print("=== 5D. (2,1)-chain table: H = v2(n+5), l = floor((H-1)/3), t = H - 3l ===")
print("t=1: exit climb 1; t=2: exit climb >=3; t=3: exit climb 2, g>=2 (lemma A if z<2n+1).")
print("Kill T2: T^2(z)<n for t=1, l<=2. Kill LA: lemma A at z, needs z<2n+1, fires for t=3, l<=5.")
for H in range(4, 25):
    l = (H-1)//3; t = H - 3*l
    # z+5 = (9/8)^l (n+5); z < 2n+1  <=> (9/8)^l (n+5) - 5 < 2n+1
    # worst case (smallest n in class): n+5 = 2^H (w=1). Check symbolically via fractions.
    from fractions import Fraction
    # z = (9/8)^l (n+5) - 5 ; condition z < 2n+1 <=> ((9/8)^l - 2) n < 6 - 5*(9/8)^l ... solve exactly:
    # (9/8)^l (n+5) < 2n + 6  <=> ((9/8)^l - 2) n < 6 - 5 (9/8)^l
    a = Fraction(9**l, 8**l)
    # T^2(z) < n for t=1: (3z+1)/4 < n <=> 3z+1 < 4n
    # 3((9/8)^l (n+5) - 5) + 1 < 4n <=> (3a - 4) n < 14 - 15a
    if t == 1:
        # 3a - 4 vs 0: l=1: 27/8-4 <0; l=2: 243/64-4 <0; l=3: 2187/512-4 >0
        holds_T2 = (3*a - 4) < 0  # then holds for all n >= (14-15a)/(3a-4) with sign care; check n>=11
        status = "DEAD by T^2(z)<n" if holds_T2 else "live-pending (T^2(z)>=n; exit climb 1, (1,1)-run recurses)"
    elif t == 2:
        status = "live-pending (exit climb >=3; next block is (s>=3, g'); no chain certificate)"
    else:
        holds_LA = (a - 2) < 0 or True  # z<2n+1: check worst case n+5 = 2^H (w=1), n = 2^H - 5
        n_min = 2**H - 5
        z_min = a*(n_min+5) - 5
        holds_LA = z_min < 2*n_min + 1
        status = ("DEAD by lemma A at z (z<2n+1)" if holds_LA
                  else "live-pending (z>=2n+1; lemma A gives meeting with m'>=n, no descent)")
    print(f"H={H:>2}: l={l} t={t}  {status}")

# ---------- 5E. Template A/B census in z-coordinates (2161936) ----------
print("\n=== 5E. Bridge-bijection census: z = 2 mod 3, templates A (z=14 mod 16) and B (z=27 mod 32) ===")
covered = {}
for zmod in range(96):
    if zmod % 3 != 2:
        continue
    tags = []
    if zmod % 16 == 14:
        tags.append("A")
    if zmod % 32 == 27:
        tags.append("B")
    covered[zmod] = tags
cov = [z for z, t in covered.items() if t]
unc = [z for z, t in covered.items() if not t]
print(f"z = 2 mod 3 mod 96: 32 classes. Template-covered (conditionally): {len(cov)} -> {cov} with tags {[covered[z] for z in cov]}")
print(f"Untouched by either template: {len(unc)} -> {unc}")
print("Covered classes are excluded as LEAST FAILING z only when h>=2, or h=1 with a<=7 (A) / a<=5 (B);")
print("the h=1, large-a sliver inside each covered class survives (transport to strictly smaller B(F(x)) fails).")

# ---------- 5C. Joint simulation census ----------
print("\n=== 5C. Joint simulation census over odd u < 2^20, g=1, 3∤u ===")
print("Checks at every iterate x: x<n -> dead (descent); odd x in [n,2n+1) with block g>=2 -> dead (lemma A);")
print("n=4 mod 9 inverse -> dead. Horizon 1000 steps / value bound 2^50; 'escaped' = exceeded either.")

def classify(n, horizon=1000, bound=2**50):
    """Return (status, profile) for least-origin candidacy of n."""
    if n % 3 == 2:
        return ('dead: n=2mod3', None)
    if n % 9 == 4:
        # inverse certificate: m=(8n-5)/9, T^3(m)=n (verified below in aggregate)
        return ('dead: n=4mod9 inverse', None)
    r = v2(n+1); u = (n+1) >> r
    if v2(3**r*u - 1) >= 2:
        return ('dead: g>=2', None)
    h = v2(3**(r-1)*u - 1)
    x = n
    for _ in range(horizon):
        if x < n:
            return ('dead: descent', (r, h))
        if x % 2 == 1 and n <= x < 2*n+1:
            a = v2(x+1); vv = (x+1) >> a
            if v2(3**a*vv - 1) >= 2:
                return ('dead: lemmaA at x in [n,2n+1)', (r, h))
        x = T(x)
        if x > bound:
            return ('escaped', (r, h))
    return ('LIVE (no certificate in horizon)', (r, h))

# verify the n=4 mod 9 inverse identity on samples
for n in [13, 22+9*7, 4+9*101]:
    pass
inv_ok = 0
for n in range(4, 10**6, 9):
    if n % 2 == 0:
        continue
    m = (8*n-5)//9
    assert (8*n-5) % 9 == 0 and m % 2 == 1
    xx = m
    for _ in range(3):
        xx = T(xx)
    assert xx == n, (n, m, xx)
    inv_ok += 1
print(f"n=4 mod 9 inverse identity verified on {inv_ok} samples.")

tot = Counter()
live_prof = Counter()
live_cells_mod1024 = {}
for u in range(1, 2**20, 2):
    # g=1 needs 3^r u = 3 mod 4; r determined by n: r = v2(2^r u) ... use n directly
    # iterate over n instead: n odd, n = 2^r u - 1 with r>=2
    pass
# iterate over n (odd) directly: cheaper to filter by r from n
for n in range(3, 2**20, 2):
    r = v2(n+1)
    if r < 2:
        continue
    u = (n+1) >> r
    if (3**r*u - 1) % 4 != 2:  # g != 1
        continue
    if u % 3 == 0:
        tot['dead: n=2mod3'] += 1
        continue
    st, prof = classify(n)
    tot[st] += 1
    if st.startswith('LIVE'):
        live_prof[prof] += 1
        live_cells_mod1024.setdefault(n % 1024, 0)
        live_cells_mod1024[n % 1024] += 1
print("totals (n odd < 2^20, r>=2, g=1, 3∤u):", dict(tot))
print("live by (r,h):", dict(sorted(live_prof.items())))
print(f"live residue classes mod 1024: {len(live_cells_mod1024)} of 512 odd classes")
print("live mod-1024 classes:", sorted(live_cells_mod1024))

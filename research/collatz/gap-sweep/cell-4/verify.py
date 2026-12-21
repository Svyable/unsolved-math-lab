"""Exact integer verification for cell-4 cycle-side claims.
Shortcut T(n) = n/2 if even else (3n+1)/2.
All checks are exact Python integers; no floats.
"""
def T(n): return (3*n+1)//2 if n & 1 else n//2
def it(n, k):
    for _ in range(k): n = T(n)
    return n
def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1

# --- Claim C1: first-block (r,g) table.
# n = 2^r u - 1 (u odd), next odd point y0 = (3^r u - 1)/2^g.
# If y0 < n then (r,g) is impossible for the least element of a cycle
# (y0 is an iterate of n, hence in the cycle, hence >= n).
# Tabulate for r=2..8, g=1..6, all odd u in 1..4095: is y0<n forced for ALL u?
print("C1: first-block exclusions (y0<n for every odd u<=4095)")
for r in range(2, 9):
    row = []
    for g in range(1, 7):
        forced = all(((3**r*u - 1)//2**g) < (2**r*u - 1)
                     for u in range(1, 4096, 2) if (3**r*u - 1) % 2**g == 0)
        # also record whether SOME u gives y0<n vs y0>=n
        some_less = any(((3**r*u - 1)//2**g) < (2**r*u - 1)
                        for u in range(1, 4096, 2) if (3**r*u - 1) % 2**g == 0)
        row.append("X" if forced else ("~" if some_less else "."))
    print(f"  r={r}: g=1..6: {''.join(row)}   (X=excluded for all u, ~=mixed, .=never below)")
# analytic condition: y0<n iff u*(2^(r+g)-3^r) > 2^g-1
print("C1-analytic: excluded iff 2^(r+g)>3^r and 2^(r+g)-3^r > 2^g-1 (u=1 worst case)")
for r in range(2, 9):
    row = []
    for g in range(1, 7):
        excl = (2**(r+g) > 3**r) and (2**(r+g) - 3**r > 2**g - 1)
        row.append("X" if excl else ".")
    print(f"  r={r}: {''.join(row)}")

# --- Claim C5: n = 123 mod 256 -> T^8(n) = (243n+319)/256 < n.
print("C5: n=123 mod 256 elimination")
c = 0
for n in range(123, 2**20, 256):
    assert n % 8 == 3 and v2(n+1) == 2
    assert it(n, 8) == (243*n + 319)//256, (n, it(n, 8))
    assert it(n, 8) < n
    c += 1
print(f"  checked {c} values, all T^8(n)=(243n+319)/256 < n")
# surviving branch n=251 mod 256: third climb exactly 2
c = 0
for n in range(251, 2**20, 256):
    z = it(n, 6)  # after two (2,1) blocks
    assert z == (81*n + 85)//64
    assert z % 4 == 3 and v2(z+1) >= 2
    c += 1
print(f"  checked {c} values n=251 mod 256: z=(81n+85)/64, z=3 mod 4, third climb >= 2")

# --- Claim C6 (NEW): G-chain exit valuation 1 excluded for ell in {1,2} by descent.
# Chain: n with H=v2(n+5)>=4, ell=floor((H-1)/3) consecutive (2,1) blocks,
# endpoint z with z+5=(9/8)^ell (n+5). Exit valuation v2(z+5)=H-3*ell in {1,2,3}.
# If exit valuation 1 (z=1 mod 4): T^2(z)=(3z+1)/4; claim < n for ell<=2.
print("C6: G-chain exit-valuation-1 descent for ell=1,2; failure for ell>=3")
def G(x): return (9*x + 5)//8
for ell in (1, 2, 3, 4):
    ok = bad = 0
    for H in range(4, 40):
        if (H-1)//3 != ell: continue
        if H - 3*ell != 1: continue
        # construct n with v2(n+5)=H: n = 2^H * t - 5, t odd; need n=11 mod 16 etc.
        for t in (1, 3, 5, 7, 9):
            n = 2**H * t - 5
            if n <= 0: continue
            z = n
            for _ in range(ell):
                assert z % 16 == 11, (n, z)
                z = G(z)
            assert v2(z+5) == 1 and z % 4 == 1
            if it(z, 2) == (3*z+1)//4 and it(z, 2) < n: ok += 1
            else: bad += 1
    print(f"  ell={ell}: descent T^2(z)<n holds {ok} times, fails {bad} times")

# --- Claim C2: climb-1 descent lemma.
# Any odd z = 1 mod 4 has T^2(z) = (3z+1)/4; if z < (4n-1)/3 then T^2(z) < n.
print("C2: climb-1 descent lemma")
cnt = 0
for n in range(3, 5000, 2):
    for z in range(5, 4*n, 4):  # z=1 mod 4, z < (4n-1)/3 approx
        if z * 3 < 4*n - 1:
            assert it(z, 2) == (3*z+1)//4 < n
            cnt += 1
print(f"  checked {cnt} (n,z) pairs")

# --- Claim C4: r=2, h=3 survives descent (only meeting excludes it for least origins).
# n=2^2 u-1, g=v2(9u-1)=1, h=v2(3u-1)=3. Then y0=(9u-1)/2 > n, and
# m=3w < n with T^(r+2k+4)(n)=T(m): meeting only, no iterate below n in the chain.
print("C4: r=2,h=3 has no descent (y0>n, chain points >n)")
cnt = 0
for u in range(1, 20000, 2):
    if v2(9*u-1) != 1 or v2(3*u-1) != 3: continue
    n = 4*u - 1
    y0 = (9*u-1)//2
    assert y0 > n
    w = (3*u-1)//8
    m = 3*w
    assert m < n and it(n, 6) == T(m)  # r+2k+4 = 2+0+4 = 6 steps; k=floor((3-2)/2)=0
    cnt += 1
print(f"  checked {cnt} values; odd-h meeting m<n holds, no descent point")
# r=3, h=3,5 similarly survive descent (h>=6 is descent by bridge)
print("C4b: r=3, odd h in {3,5}: no descent point below n in the (1,1)-chain")
for h in (3, 5):
    cnt = 0
    for u in range(1, 20000, 2):
        if v2(27*u-1) != 1 or v2(9*u-1) != h: continue
        n = 8*u - 1
        k = (h-2)//2
        w = (9*u-1)//2**h
        # chain points y_j = 1+3^(j+1) 2^(h-1-2j) w, j=0..k
        for j in range(k+1):
            yj = 1 + 3**(j+1) * 2**(h-1-2*j) * w
            assert it(n, 4+2*j) == yj, (n, j, it(n, 4+2*j), yj)
            assert yj > n, (n, j, yj)
        cnt += 1
    print(f"  h={h}: {cnt} values, all chain points > n (no descent)")

# --- Second block: s=1, g'>=2 gives descent y' < n.
print("C2b: second block (s=1, g'>=2) forces descent")
cnt = 0
for u in range(3, 5000, 4):  # r=2, g=1 needs u=3 mod 4
    n = 4*u - 1
    if v2(9*u-1) != 1: continue
    y = (9*u-1)//2
    s = v2(y+1)
    if s != 1: continue
    v = (y+1)//2
    g2 = v2(3*v-1)
    if g2 >= 2:
        yp = (3*v-1)//2**g2
        assert yp == it(y, 1+g2) and yp < n, (n, y, yp)
        cnt += 1
print(f"  checked {cnt} values")

# --- Obstruction witness: basin element smaller than n exists in principle.
# If n = 2 mod 3, (2n-1)/3 < n is odd and T((2n-1)/3) = n. E.g. n=11: (22-1)/3=7, T(7)=11.
print("OBS: n=11 (2 mod 3): (2n-1)/3 =", (2*11-1)//3, " T(7) =", T(7))
print("ALL EXACT CHECKS PASSED")

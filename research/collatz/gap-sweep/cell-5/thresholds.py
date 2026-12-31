"""Cell 5, Part 4: exact thresholds, exit refinement, joint census, (2,1)-chain table, template census."""
from collections import Counter

def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1

def u0_of(r, h):
    mod = 2**(h+1)
    return ((1 + 2**h) * pow(3**(r-1), -1, mod)) % mod

def holds_for_all_u(r, h, coef, rhs):
    if coef == 0:
        return rhs > 0
    u0 = u0_of(r, h)
    if coef < 0:
        return coef * u0 < rhs
    return False

# ---------- 4A. Thresholds h_dagger (odd h) and k_m_even, r=2..30; check smallest-u never flips ----------
print("=== 4A. Thresholds ===")
print("h_dagger(r): smallest odd h with m<n for ALL u (odd-h bridge kills h>=h_dagger).")
print("k_m_even(r): smallest k with m<n for ALL u at even h=2k+2 (g'>=2 half dies).")
print("Kmax(r): largest k with y_k<n FAILING for large u (descent kills k>Kmax).")
print("Also: does holds_for_all_u ever disagree with the coefficient sign? (M)=m-ineq, (Y)=y-ineq")
bad = []
for r in range(2, 31):
    hd = None
    for h in range(3, 200, 2):
        k = (h-2)//2
        if holds_for_all_u(r, h, 3**(r+k) - 2**(r+h), 3**(k+1) - 2**h):
            hd = h; break
    kme = None
    for k in range(0, 100):
        h = 2*k+2
        if holds_for_all_u(r, h, 3**(r+k) - 2**(r+h), 3**(k+1) - 2**h):
            kme = k; break
    kmax = -1
    for k in range(0, 100):
        if 3**(r+k) - 2**(r+2*k+1) < 0:
            break
        kmax = k
    # disagreement check over the wedge
    for h in range(2, 2*kmax+4):
        k = (h-2)//2
        cM, rM = 3**(r+k) - 2**(r+h), 3**(k+1) - 2**h
        cY, rY = 3**(r+k) - 2**(r+2*k+1), 3**(k+1) - 2**(2*k+2)
        if holds_for_all_u(r, h, cM, rM) != (cM < 0 and cM * u0_of(r, h) < rM):
            bad.append(('M', r, h))
        if cM < 0 and not (cM * u0_of(r, h) < rM):
            bad.append(('M-small-u-fails', r, h))
        if cY < 0 and not (cY * u0_of(r, h) < rY):
            bad.append(('Y-small-u-fails', r, h))
    print(f"r={r:>2}: h_dagger={hd:>3}  k_m_even={kme:>2} (even h>={2*kme+2 if kme is not None else '?'})  Kmax={kmax:>2}")
print("small-u disagreements (empty = coefficient sign decides everywhere):", bad)

# ---------- 4B. Exit refinement: s and g' distribution, brute-forced ----------
print("\n=== 4B. Exit refinement: within surviving even-h classes, (s, g') split ===")
def T(n): return (3*n+1)//2 if n & 1 else n//2
def it(n, j):
    for _ in range(j): n = T(n)
    return n
for r in (2, 3, 4, 5, 6):
    cnt = Counter()
    for u in range(1, 400000, 2):
        if 3**r*u % 4 != 3 or u % 3 == 0:
            continue
        n = 2**r*u - 1
        h = v2(3**(r-1)*u - 1)
        k = (h-2)//2
        if k > 12:
            cnt['deep k>12'] += 1; continue
        w = (3**(r-1)*u - 1)//2**h; m = 3**(k+1)*w
        y = it(n, r+1+2*k)
        if y < n:
            cnt['dead y_k<n'] += 1; continue
        if h % 2 == 1:
            cnt['odd-h, m<n' if m < n else 'odd-h, m>=n (LIVE)'] += 1; continue
        s = v2(y+1); vv = (y+1) >> s
        gp = v2(3**s*vv - 1)
        cnt[f'even-h s={s} gprime={gp}'] += 1
    # summarize: group by s, show g'=1 fraction
    tot_live = sum(v for kk, v in cnt.items() if 'LIVE' in kk or 'gprime=1' in kk)
    print(f"r={r}: live-ish={tot_live}; " + "; ".join(f"{kk}:{vv}" for kk, vv in sorted(cnt.items())))

"""Cell 5, Part 5C (corrected): symbolic collapsed-block recursion census.

CORRECTION to the first 5C attempt: running the RAW orbit to descent is vacuous --
every terminating n descends, so that census returned 0 live. The correct census is the
SYMBOLIC collapsed-block recursion: follow odd block-starts x (each block compressed
to its endpoint), apply only the proved local certificates at each block, and stop at
the first certificate or at depth K. "Live to depth K" = no certificate fired in the
first K collapsed blocks. Certificates (all from PP-0008 PR #12, replay-verified):
  C0 inverse on n: 3|u (n=2 mod 3) or n=4 mod 9 -> dead.
  C1 at odd block-start x on n's orbit: if x < n -> dead (descent; x is an orbit point).
  C2 at odd x in [n, 2n+1) with block g>=2 -> dead (lemma A meeting with (x-1)/2 < n).
  C3 at g=1 block (r>=1): y_k = end of (1,1)-run; y_k < n -> dead;
     h odd and m < n -> dead (odd-h bridge meeting with m).
     (h even, g'>=2, m<n is C2 applied at the exit block y_k, since (y_k-1)/2 = m.)
  C4 cylinder certificates (b2058e5) at the first block: w = 3^(r-1) u mod 2^18 in the
     certified set -> dead (regenerated below from the note's script).
Valuations are computed on the representative u0 < 2^20; a valuation >= 20 is class-
unstable -> mark the cell DEEP (unresolved at this modulus), not live.
"""
from collections import Counter

def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1

def T(n): return (3*n+1)//2 if n & 1 else n//2

# ---------- regenerate cylinder certificates (b2058e5 script) ----------
def affine(word):
    a, b = 1, 0
    for i, c in enumerate(word):
        if c == '1': a, b = 3*a, 3*b + 2**i
    return a, b

def step(x): return (3*x+1)//2 if x % 2 else x//2

def enumerate_bridges(K):
    M = 1 << K; leaves = {}
    for a in range(1, M, 4):
        A, B = 3*M, 3*a-1; C, D = M, a-1; p = q = ''
        for j in range(1, K+1):
            p += str(B % 2); q += str(D % 2)
            if B % 2: A, B = 3*A//2, (3*B+1)//2
            else: A, B = A//2, B//2
            if D % 2: C, D = 3*C//2, (3*D+1)//2
            else: C, D = C//2, D//2
            if A == C and B == D:
                key = (j, a % (1 << j))
                assert leaves.setdefault(key, (p, q)) == (p, q)
                break
    return leaves

K = 18
L = enumerate_bridges(K)
cert_residues = set()  # w mod 2^18 covered
for (k, a), (p, q) in L.items():
    for b in range(a, 1 << K, 1 << k):
        cert_residues.add(b)
assert len(L) == 787 and len(cert_residues) == 6882, (len(L), len(cert_residues))
print(f"cylinders regenerated: {len(L)} certificates, {len(cert_residues)} residues w mod 2^18 "
      f"({len(cert_residues)/65536:.4%} of w=1 mod 4)")

# ---------- symbolic block recursion ----------
DEEP = 20  # valuations >= DEEP are class-unstable at modulus 2^20

def block_params(x):
    """(a, v, g) for odd x = 2^a v - 1."""
    a = v2(x+1); v = (x+1) >> a; g = v2(3**a*v - 1)
    return a, v, g

def next_odd(x):
    """Next odd point after odd x, and its block params. Returns (y, a, v, g, deep_flag)."""
    a, v, g = block_params(x)
    y = (3**a*v - 1) >> g
    return y, a, v, g, (g >= DEEP)

def collapse_run(x, n):
    """Apply C3 to the g=1 block at x. Returns (status, next_x) where status is
    'dead: ...' or 'continue' with next_x = exit block start (y_k if h even, else None
    since odd-h bridge already met m -- but the orbit continues at y_k regardless;
    for the recursion we follow the ORBIT, so next_x = y_k in all cases, with the
    bridge recorded as a certificate only when m < n)."""
    a, v, g = block_params(x)
    assert g == 1
    # h = v2(3^(a-1) v - 1); for a>=1 this is >= 2 when g=1
    h = v2(3**(a-1)*v - 1)
    if h >= DEEP:
        return ('deep', None)
    w = (3**(a-1)*v - 1) >> h
    k = (h-2)//2
    m = 3**(k+1)*w
    yk = 1 + 3**(k+1)*(2**(h-1-2*k))*w
    if yk < n:
        return ('dead: y_k<n (descent at (1,1)-run end)', None)
    if h % 2 == 1 and m < n:
        return ('dead: odd-h bridge m<n', None)
    return ('continue', yk)

def classify_symbolic(n, depth=8):
    """Symbolic collapsed-block recursion from n. Returns (status, profile)."""
    r = v2(n+1); u = (n+1) >> r
    if u % 3 == 0:
        return ('dead: n=2mod3', None)
    if n % 9 == 4:
        return ('dead: n=4mod9 inverse', None)
    a, v, g = block_params(n)
    if g >= 2:
        return ('dead: g>=2 at n', None)
    if g >= DEEP:
        return ('deep', None)
    # C4: cylinder certificate at the first block
    w0 = 3**(r-1)*u
    if (w0 % (1 << K)) in cert_residues:
        return ('dead: cylinder cert (depth<=18)', None)
    # C4b: cylinder certificate at EVERY block-start x in [n,2n+1) with g=1:
    # w_x = 3^(a-1) v; if w_x mod 2^18 is certified, T^(a+k)(x) = T^(a-1+k)((x-1)/2)
    # with (x-1)/2 < n -> dead. (b2058e5 pair, applied at x instead of n.)
    x = n
    prof = []
    for _ in range(depth):
        if x < n:
            return ('dead: descent at block start', tuple(prof))
        a, v, g = block_params(x)
        if g >= DEEP:
            return ('deep', tuple(prof))
        if n <= x < 2*n+1 and g >= 2:
            return ('dead: lemmaA at x in [n,2n+1)', tuple(prof))
        if g == 1:
            if n <= x < 2*n+1:
                wx = 3**(a-1)*v
                if (wx % (1 << K)) in cert_residues:
                    return ('dead: cylinder cert at x in [n,2n+1)', tuple(prof))
            st, nx = collapse_run(x, n)
            prof.append((a, 'g1'))
            if st != 'continue':
                return (st, tuple(prof))
            x = nx
        else:
            # g >= 2 but x >= 2n+1: no lemma-A exclusion; follow to next odd point
            y, a2, v2_, g2, deep = next_odd(x)
            prof.append((a, f'g{g2}'))
            if deep:
                return ('deep', tuple(prof))
            if y < n:
                return ('dead: descent after g>=2 block', tuple(prof))
            x = y
    return ('LIVE to depth %d' % depth, tuple(prof))

# sanity: recursion block-starts = raw orbit odd points that FOLLOW a halving (plus n).
# Mid-climb odd points (e.g. 41 in 27's orbit) are NOT block-starts; the recursion jumps
# from a block-start straight to its block endpoint, which is the next halving-following odd.
def raw_block_starts(n0, count=6):
    out = [n0]
    x = n0
    prev_even = False
    guard = 0
    while len(out) < count and guard < 500:
        guard += 1
        y = T(x)
        if y % 2 == 1 and x % 2 == 0:
            out.append(y)
        x = y
    return out

for n0 in [27, 31, 39, 47, 63, 97, 127, 199]:
    raw = raw_block_starts(n0, 6)
    sym = [n0]
    x = n0
    for _ in range(5):
        a, v, g = block_params(x)
        if g == 1:
            st, nx = collapse_run(x, n0)
            y = (3**a*v - 1) >> g  # first odd endpoint of this block
            sym.append(y)
            x = y
        else:
            y, _, _, _, _ = next_odd(x)
            sym.append(y)
            x = y
    assert sym == raw, (n0, sym, raw)
print("sanity: symbolic block-starts match raw halving-following odd points on samples: OK")

tot = Counter()
live_by_r = Counter()
deep_n = 0
for n in range(3, 2**20, 2):
    r = v2(n+1)
    if r < 2:
        continue
    u = (n+1) >> r
    if (3**r*u - 1) % 4 != 2:  # g != 1
        continue
    st, prof = classify_symbolic(n, depth=8)
    tot[st] += 1
    if st.startswith('LIVE'):
        live_by_r[r] += 1
print("totals (n odd < 2^20, r>=2, g=1; symbolic recursion, depth 8):")
for kk, vv in sorted(tot.items()):
    print(f"  {kk}: {vv}")
print("live to depth 8 by r:", dict(sorted(live_by_r.items())))
print("live fraction overall:",
      sum(v for k, v in tot.items() if k.startswith('LIVE')) / sum(tot.values()))

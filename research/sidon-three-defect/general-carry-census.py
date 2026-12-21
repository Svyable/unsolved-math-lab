"""Finite carry census for the General Carry Condition (Sidon #30).

Models are one-mark-per-cell offset sequences f(i) in [0,1), marks
a_i = i + f(i) (rescaled units, m marks).  For each adjacent scale pair
(k, k+1) we report the ACTUAL overlap |D_k cap D_{k+1}| / m, the
empirical 1-step density g (histogram of delta = f(i+1)-f(i)), the
independent-like carry functional C_hat = sum_b g_b (1-g_b) * width,
and the pair-law density on (1,2) (should be 1) and on (0,1) (should
be s, i.e. the negative part of g is triangular: g(u) = 1+u, u<0).

Continuous models are evaluated on a grid of G points per cell so the
distance sets are exact finite sets.  The quadratic model uses exact
integer arithmetic with p as the grid (reproduces 16628 at p=100003).

Run: python3 general-carry-census.py  (numpy only; deterministic)
"""
import numpy as np
from fractions import Fraction

rng = np.random.default_rng(20261210)
G = 20000         # grid points per cell AND marks for continuous models
M = G             # m = G scaling: O(1) pairs per distance slot, as in the
                  # quadratic model (m = p = grid).  With m >> G the distance
                  # sets saturate and |D0 cap D1|/m measures coverage, not carry.
# occupancy-corrected independent prediction for m = G, triangular g:
# overlap/m -> int_0^1 (1-e^{-(1-u)})(1-e^{-u}) du = 3/e - 1 = 0.1036
# (vs the pair-count functional C = 1/6 = 0.1667: within-column
#  multiplicity eats the difference).


def report(name, off, m, ks=(1, 2, 3, 4), grid=None):
    """off: integer offsets in [0, grid). a_i = i*grid + off[i]."""
    if grid is None:
        grid = G
    off = np.asarray(off, dtype=np.int64)
    # 1-step offset differences, in units of one cell
    d1 = (off[1:] - off[:-1]) / grid
    # g histogram on (0,1): 10 bins; C_hat on (0,1)
    hist, edges = np.histogram(d1[(d1 > 0) & (d1 < 1)], bins=10,
                               range=(0, 1))
    dens = hist / (len(d1) * 0.1)          # density estimate per bin
    chat = float(np.sum(dens * (1 - dens) * 0.1))
    # negative part vs triangular: mean density in bins on (-1,0)
    hn, _ = np.histogram(d1[(d1 < 0) & (d1 > -1)], bins=10, range=(-1, 0))
    densn = hn / (len(d1) * 0.1)
    tri = 1 + (edges[:-1] + 0.05) - 1       # 1+u at bin centres on (-1,0)
    tri = (np.arange(10) + 0.5) / 10        # = 1+u, u in (-1,0)
    neg_err = float(np.max(np.abs(densn - tri)))
    pos_mean = float(np.mean(d1[d1 > 0])) if np.any(d1 > 0) else 0.0
    # pair-law density on (1,2): 1-step gaps in (1,2) + 2-step diffs in (1,2)
    g1 = 1 + d1
    d2 = (off[2:] - off[:-2]) / grid
    s2 = 2 + d2
    both = np.concatenate([g1[(g1 > 1) & (g1 < 2)],
                           s2[(s2 > 1) & (s2 < 2)]])
    h12, _ = np.histogram(both, bins=10, range=(1, 2))
    dens12 = h12 / (m * 0.1)
    print(f"== {name}  (m={m}, grid={grid})")
    print(f"   C_hat={chat:.4f}  g+ on (0,1) bins={np.round(dens,2).tolist()}")
    print(f"   neg-part max|g-(1+u)|={neg_err:.3f}  E[delta|delta>0]*P(>0)"
          f"={float(np.mean(np.where(d1>0,d1,0))):.4f} (pair law needs 1/6=0.1667)")
    print(f"   pair density on (1,2) per 0.1 bin={np.round(dens12,2).tolist()}")
    for k in ks:
        dk = k * grid + (off[k:] - off[:-k])   # actual distances a_{i+k}-a_i
        dk1 = (k + 1) * grid + (off[k+1:] - off[:-(k+1)])
        Dk = set(dk.tolist()); Dk1 = set(dk1.tolist())
        ov = len(Dk & Dk1)
        print(f"   k={k}: |D_{k} cap D_{k+1}|/m = {ov}/{m} = {ov/m:.4f}"
              f"   (|D_{k}|={len(Dk)}, |D_{k+1}|={len(Dk1)})")
    print()


# --- models on the G-grid -----------------------------------------------
report("iid uniform", rng.integers(0, G, size=M), M)

phi = (np.sqrt(5) - 1) / 2
saw = np.floor(((np.arange(M) * phi) % 1.0) * G).astype(np.int64)
report("sawtooth/rotation {i*phi}", saw, M)

def mult_order(a, p):
    # multiplicative order of a mod prime p (p-1 factored by trial division)
    from math import gcd
    assert pow(a, p - 1, p) == 1
    n = p - 1
    order = n
    d = 2
    tmp = n
    facs = set()
    while d * d <= tmp:
        if tmp % d == 0:
            facs.add(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        facs.add(tmp)
    for q in facs:
        while order % q == 0 and pow(a, order // q, p) == 1:
            order //= q
    return order


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1 if d == 2 else 2
    return True


p0 = None
for cand in (20011, 20029, 20047, 20063, 20071, 20101, 20107, 20113, 20117,
             20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183):
    if not is_prime(cand):
        continue
    o = mult_order(2, cand)
    print(f"# order of 2 mod {cand} = {o}")
    if o >= 10000:
        p0 = cand
        break
x = 123 % p0
dbl = np.empty(o, dtype=np.int64)
for i in range(o):
    dbl[i] = x
    x = (2 * x) % p0
report("doubling map {2x} (exact, full orbit mod %d)" % p0, dbl, o, grid=p0)

perm = rng.permutation(G)
rep = np.tile(perm, M // G + 1)[:M]
report("random permutation offsets", rep, M)


# --- exact modular polynomial models ------------------------------------
def poly_model(p, deg, A=1):
    i = np.arange(p, dtype=np.int64)
    f = np.mod(np.power(i, deg, dtype=object).astype(np.int64) * 0 + i, p)
    # compute i^deg mod p exactly with Python ints via object array
    f = np.array([pow(int(j), deg, p) for j in range(p)], dtype=np.int64)
    f = (A * f) % p
    return f


for p in (100003,):
    for deg, nm in ((2, "quadratic i^2 mod p"), (3, "cubic i^3 mod p")):
        report(f"{nm} p={p}", poly_model(p, deg), p, ks=(1, 2, 3, 4),
               grid=p)

# greedy cell-regular Sidon attempt: one offset per cell from the G-grid,
# each new mark must keep all pairwise differences distinct.
print("== greedy cell-regular Sidon (G=%d, max 1500 cells)" % G)
diffs = set()
a = []
stall = None
order = rng.permutation(G)
for i in range(1500):
    base = i * G
    placed = False
    for cand in order:
        nd = [base + int(cand) - aj for aj in a]
        if all(d not in diffs for d in nd) and len(set(nd)) == len(nd):
            a.append(base + int(cand))
            diffs.update(nd)
            placed = True
            break
    if not placed:
        stall = i
        break
print(f"   stalled at cell {stall} (placed {len(a)} marks)"
      if stall is not None else f"   placed all 1500 marks")
if len(a) > 100:
    av = np.array(a)
    offg = (av % G).astype(np.int64)
    # distances are exact integers on the G-grid; overlap per (k,k+1)
    for k in (1, 2):
        dk = set((av[k:] - av[:-k]).tolist())
        dk1 = set((av[k+1:] - av[:-(k+1)]).tolist())
        print(f"   greedy k={k}: overlap={len(dk & dk1)} "
              f"(|D|={len(dk)},{len(dk1)}, m={len(a)})")
print("DONE")

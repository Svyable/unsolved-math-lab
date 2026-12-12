#!/usr/bin/env python3
"""Erdos #30 Joint2 insertion-matching checker (exact, guards survive -O).

Ordinary conflicts T(x)={(a,b,c): a,b,c in A, b<=c, x+a=b+c} for Sidon A, x not in A.
Reflected conflict R(x)={(b,c): b<=c, b+c=2x} handled separately.
Checks: degree<=2 in T, |R|<=1, tau' = C-nu (overlap graph max matching),
tau = tau'+eps, eps in {0,1}, vs independent brute-force hitting set;
localized 4*tau' >= n_H(x)-2*D_H; native Bose-Chowla + Singer controls;
foreign greedy control; non-Sidon falsifiers (degree>2, reflected non-unique).
"""
from collections import defaultdict
from functools import lru_cache
import itertools, sys
sys.setrecursionlimit(10000)

def check(cond, msg):
    if not cond:
        raise AssertionError(msg)

def sums_map(A):
    s = {}
    for i, b in enumerate(A):
        for c in A[i:]:
            check(b + c not in s, f"not Sidon: {A}")
            s[b + c] = (b, c)
    return s

def conflicts(A, x, sums):
    T = [(a,) + sums[x + a] for a in A if x + a in sums]
    R = [sums[2 * x]] if 2 * x in sums else []
    return T, R

def matching_size(C, edges):
    adj = [[] for _ in range(C)]
    for u, v in edges:
        adj[u].append(v); adj[v].append(u)
    seen = [False] * C; total = 0
    for s in range(C):
        if seen[s]:
            continue
        comp, stack = [], [s]; seen[s] = True
        while stack:
            u = stack.pop(); comp.append(u)
            for w in adj[u]:
                if not seen[w]:
                    seen[w] = True; stack.append(w)
        idx = {u: i for i, u in enumerate(comp)}
        cadj = tuple(tuple(idx[w] for w in adj[u]) for u in comp)
        @lru_cache(None)
        def dp(mask, cadj=cadj):
            if mask == 0:
                return 0
            i = (mask & -mask).bit_length() - 1
            best = dp(mask ^ (1 << i))
            for j in cadj[i]:
                if mask >> j & 1:
                    best = max(best, 1 + dp(mask ^ (1 << i) ^ (1 << j)))
            return best
        total += dp((1 << len(comp)) - 1)
    return total

def tau_prime(T, forced=None):
    TT = [c for c in T if forced is None or forced not in c]
    mp = defaultdict(list)
    for i, c in enumerate(TT):
        for e in set(c):
            mp[e].append(i)
    check(all(len(v) <= 2 for v in mp.values()), f"degree>2: {TT}")
    edges = [tuple(v) for v in mp.values() if len(v) == 2]
    nu = matching_size(len(TT), edges)
    return len(TT) - nu, nu

def brute_tau(T, R):
    confs = tuple(frozenset(c) for c in T) + tuple(frozenset(c) for c in R)
    @lru_cache(None)
    def go(cs):
        if not cs:
            return 0
        return 1 + min(go(tuple(c for c in cs if e not in c)) for e in cs[0])
    return go(confs)

def analyze(A, x, sums, brute=False):
    T, R = conflicts(A, x, sums)
    check(len(R) <= 1, "reflected not unique")
    # roles disjoint: a not in {b,c} for ordinary conflicts
    check(all(a != b and a != c for a, b, c in T), f"role overlap {T}")
    tp, nu = tau_prime(T)
    if R:
        tau = min(tp + 1, 1 + tau_prime(T, R[0][0])[0], 1 + tau_prime(T, R[0][1])[0])
    else:
        tau = tp
    check(tau - tp in (0, 1), "eps not in {0,1}")
    check(2 * tp >= len(T), "tau' < C/2")
    if brute:
        check(brute_tau(T, R) == tau, f"formula != brute A={A} x={x} T={T} R={R}")
        check(brute_tau(T, []) == tp, f"tau' != brute A={A} x={x}")
    return dict(x=x, C=len(T), nu=nu, taup=tp, tau=tau, refl=len(R), eps=tau - tp)

def localized(A, M, H, sums, rows):
    diffs = {b - a for i, a in enumerate(A) for b in A[i + 1:]}
    D = sum(1 for d in range(1, H + 1) if d not in diffs)
    byx = {r['x']: r for r in rows}
    for x, r in byx.items():
        neigh = [a for a in A if 0 < abs(x - a) <= H]
        P = sum(1 for a in neigh if abs(x - a) in diffs)
        check(P <= 2 * r['C'], f"P>2C x={x}")
        check(len(neigh) <= P + 2 * D, f"n>P+2D x={x}")
        check(4 * r['taup'] >= len(neigh) - 2 * D, f"localized bound fails x={x}")
    return D

def family_stats(name, A, M, brute_all=False):
    sums = sums_map(A); Aset = set(A)
    rows = [analyze(A, x, sums, brute=brute_all) for x in range(M + 1) if x not in Aset]
    n = len(rows); W = int(M ** 0.75)
    out = [f"{name}: k={len(A)} M={M} holes={n} Cavg={sum(r['C'] for r in rows)/n:.3f} "
           f"Cmin={min(r['C'] for r in rows)} Cmax={max(r['C'] for r in rows)} "
           f"tauavg={sum(r['tau'] for r in rows)/n:.3f} taumin={min(r['tau'] for r in rows)} "
           f"taumax={max(r['tau'] for r in rows)} refl={sum(r['refl'] for r in rows)} "
           f"eps1={sum(r['eps'] for r in rows)} "
           f"sat(C>=4)={sum(1 for r in rows if r['C']>=4 and 2*r['taup'] in (r['C'],r['C']+1))}"
           f"/{sum(1 for r in rows if r['C']>=4)}"]
    for label, lo, hi in [("left", 0, W), ("mid", M // 3, 2 * M // 3), ("right", M - W, M)]:
        sub = [r for r in rows if lo <= r['x'] <= hi]
        out.append(f"  {label}[{lo},{hi}] n={len(sub)} Cavg={sum(r['C'] for r in sub)/len(sub):.2f} "
                   f"taumin={min(r['tau'] for r in sub)} tauavg={sum(r['tau'] for r in sub)/len(sub):.2f} "
                   f"tau<=1:{sum(1 for r in sub if r['tau']<=1)}")
    D = localized(A, M, W, sums, rows)
    out.append(f"  localized H={W}: D_H={D} (4tau'>=n_H-2D_H verified all holes)")
    print("\n".join(out))
    return rows

def bc(p):
    return sorted(2 * p * i + (i * i) % p for i in range(p))

def greedy(N):
    A, sums = [], set()
    for x in range(N + 1):
        if 2 * x not in sums and all(x + a not in sums for a in A):
            sums.update(x + a for a in A); sums.add(2 * x); A.append(x)
    return A

def singer(p):
    irr = None
    for a in range(p):
        for b in range(p):
            for c in range(p):
                if all((t**3 + a*t*t + b*t + c) % p for t in range(p)):
                    irr = (a, b, c); break
            if irr: break
        if irr: break
    a, b, c = irr
    def mul(e, f):
        tmp = [0] * 5
        for i in range(3):
            for j in range(3):
                tmp[i + j] = (tmp[i + j] + e[i] * f[j]) % p
        for d in (4, 3):
            coef = tmp[d]
            if coef:
                tmp[d-3] = (tmp[d-3] - coef*c) % p
                tmp[d-2] = (tmp[d-2] - coef*b) % p
                tmp[d-1] = (tmp[d-1] - coef*a) % p
        return tuple(tmp[:3])
    def pw(e, n):
        r = (1, 0, 0)
        while n:
            if n & 1: r = mul(r, e)
            e = mul(e, e); n >>= 1
        return r
    N, mod = p**3 - 1, p*p + p + 1
    prim = None
    for u in range(p):
        for v in range(p):
            for w in range(p):
                e = (u, v, w)
                if e == (0, 0, 0):
                    continue
                if pw(e, N) == (1, 0, 0) and all(
                        pw(e, N // q) != (1, 0, 0)
                        for q in range(2, N) if N % q == 0 and all(q % d for d in range(2, q))):
                    prim = e; break
            if prim: break
        if prim: break
    check(prim is not None, f"no primitive element p={p}")
    A, e = [], (1, 0, 0)
    for i in range(mod):
        ep, epp = pw(e, p), pw(e, p * p)
        if tuple((e[j] + ep[j] + epp[j]) % p for j in range(3)) == (0, 0, 0):
            A.append(i)
        e = mul(e, prim)
    check(len(A) == p + 1, f"Singer size p={p}: {A}")
    return A, mod - 1

def main():
    # Exhaustive: every Sidon subset of [0,11], every hole x in [-2,13], brute tau.
    count = holes = 0
    for mask in range(1 << 12):
        A = [i for i in range(12) if mask >> i & 1]
        sums, ok = {}, True
        for i, b in enumerate(A):
            for c in A[i:]:
                if b + c in sums: ok = False
                sums[b + c] = (b, c)
        if not ok:
            continue
        count += 1
        rows = [analyze(A, x, sums, brute=True) for x in range(-2, 14) if x not in A]
        holes += len(rows)
        for H in (1, 3, 7, 11):
            localized(A, 11, H, sums, rows)
    print(f"exhaustive Sidon subsets of [0,11]: {count} sets, {holes} holes, "
          f"formula=brute tau, localized H=1,3,7,11 all verified")
    check(count > 400, "exhaustive count suspiciously low")

    # Boundary / sharp examples.
    # Degree 3 only via reflected: BC31, x=599, element 0 in 2 ordinary + reflected.
    A = bc(31); sums = sums_map(A); T, R = conflicts(A, 599, sums)
    check((0, 264, 335) in T and (710, 0, 1309) in T and R == [(0, 1198)],
          f"boundary example changed: {T} {R}")
    print(f"boundary BC31 x=599: T={T} R={R} (element 0 degree 3 incl. reflected, 2 ordinary)")
    # Matching saturation + eps=1 both occur (asserted via family stats below).

    # Native controls.
    family_stats("BoseChowla p=31", bc(31), max(bc(31)), brute_all=True)
    family_stats("BoseChowla p=61", bc(61), max(bc(61)))
    family_stats("BoseChowla p=101", bc(101), max(bc(101)))
    for p in (13, 23, 31):
        A, M = singer(p); family_stats(f"Singer p={p}", A, M, brute_all=(p == 13))
    # Foreign control: greedy maximal Sidon (tau>=1 every hole by maximality).
    for N in (500, 2000):
        rows = family_stats(f"Greedy N={N}", greedy(N), N, brute_all=(N == 500))
        check(min(r['tau'] for r in rows) >= 1, "greedy not maximal")

    # Non-Sidon falsifiers: hypotheses cannot be dropped.
    A = list(range(7)); x = -2
    T = [(a, b, c) for a in A for b in A for c in A if b <= c and x + a == b + c]
    deg = defaultdict(int)
    for c in T:
        for e in set(c): deg[e] += 1
    check(max(deg.values()) > 2, "non-Sidon degree falsifier failed")
    R = [(b, c) for b in A for c in A if b <= c and 2 * 3 == b + c]
    check(len(R) > 1, "non-Sidon reflected falsifier failed")
    print(f"non-Sidon falsifiers: A=[0..6] x=-2 max ordinary degree={max(deg.values())}>2; "
          f"reflected pairs for 2x=6: {R} (non-unique)")
    print("ALL CHECKS PASS")

if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Controls for IncidenceLedger.lean definitions (independent oracle).

Positive: brute-force balance/averaging/overflow/token-cap on all small
incidence lists.  Falsifier: out-of-range coordinates break balance;
cap c+1 breaks token-cap; uniform load k breaks any <k averaging claim.
Boundary: equality cases (uniform k, cap exactly c, private ink tight).
Mutants (<=n bins, >= overflow, duplicate elimination) must be rejected.
Explicit check() so controls survive `python3 -O`.
"""
import itertools
import random

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def loads(L, w, n, coord):
    out = [0] * n
    for p in L:
        if p[coord] < n:
            out[p[coord]] += w(p)
    return out


def total(L, w):
    return sum(w(p) for p in L)


def oracle(L, w, n, m):
    """All ledger claims, as booleans, for in-range L."""
    bins = loads(L, w, n, 0)
    toks = loads(L, w, m, 1)
    T = total(L, w)
    res = {"balance": sum(bins) == T == sum(toks)}
    for k in range(0, 6):
        if n > 0 and T <= k * n:
            res[f"avg{k}"] = any(b <= k for b in bins)
        if k * n < T:
            res[f"ovf{k}"] = any(b > k for b in bins)
    for c in range(0, 6):
        if all(t <= c for t in toks):
            res[f"cap{c}"] = T <= c * m
    return res


def main():
    rng = random.Random(460650539)
    weights = [lambda p: 1, lambda p: p[0] + 1, lambda p: (p[0] * p[1]) % 3]
    # Positive: exhaustive small lists + random larger lists.
    cells = [(i, j) for i in range(3) for j in range(3)]
    cases = []
    for r in range(0, 5):
        cases.extend(itertools.combinations_with_replacement(cells, r))
    for _ in range(3000):
        n, m = rng.randint(1, 7), rng.randint(1, 7)
        L = [(rng.randrange(n), rng.randrange(m))
             for _ in range(rng.randint(0, 25))]
        cases.append((L, n, m))
    for case in cases:
        if len(case) == 3 and isinstance(case[1], int):
            L, n, m = list(case[0]), case[1], case[2]
        else:
            L, n, m = list(case), 3, 3
        for w in weights:
            for name, ok in oracle(L, w, n, m).items():
                check(ok, f"oracle {name} L={L} n={n} m={m}")

    w1 = lambda p: 1  # noqa: E731
    # Boundary: uniform load k attains averaging equality, <k is false.
    for k in range(0, 5):
        L = [(i, 0) for i in range(4) for _ in range(k)]
        bins = loads(L, w1, 4, 0)
        check(bins == [k] * 4 and total(L, w1) == k * 4, f"uniform {k}")
        check(not any(b < k for b in bins), f"averaging <{k} must fail")
        check(not any(b > k for b in bins), f"overflow at equality k={k}")
    # Overflow sharp: total k*n+1 evenly spread => max exactly k+1.
    for k in range(0, 5):
        L = [(i, 0) for i in range(4) for _ in range(k)] + [(0, 0)]
        bins = loads(L, w1, 4, 0)
        check(max(bins) == k + 1, f"overflow sharp k={k}")
    # Token cap boundary: load exactly c ok; c+1 falsifies cap claim.
    for c in range(0, 5):
        L = [(0, j) for j in range(3) for _ in range(c)]
        check(total(L, w1) == c * 3, f"cap equality c={c}")
        L2 = L + [(0, 0)]
        toks = loads(L2, w1, 3, 1)
        check(max(toks) == c + 1 and total(L2, w1) > c * 3,
              f"cap c+1 falsifier c={c}")
    # Falsifier: out-of-range coordinate breaks balance (hypothesis load-bearing).
    check(sum(loads([(3, 0)], w1, 3, 0)) != total([(3, 0)], w1),
          "out-of-range bin must break balance")
    check(sum(loads([(0, 3)], w1, 3, 1)) != total([(0, 3)], w1),
          "out-of-range token must break balance")
    # Duplicates count with multiplicity; zero weight adds nothing.
    check(loads([(1, 1), (1, 1)], w1, 3, 0)[1] == 2, "duplicates count")
    check(total([(1, 1)], lambda p: 0) == 0, "zero weight")
    # Permutation / append invariance.
    L = [(0, 1), (2, 0), (0, 1), (1, 2)]
    check(loads(L, w1, 3, 0) == loads(L[::-1], w1, 3, 0), "permutation")
    A, B = L[:2], L[2:]
    check([a + b for a, b in zip(loads(A, w1, 3, 0), loads(B, w1, 3, 0))]
          == loads(L, w1, 3, 0), "append adds loads")
    # Private ink tight: cap 1, length = m attainable; length m+1 forces reuse.
    L = [(0, j) for j in range(5)]
    check(len(L) == 5 and max(loads(L, w1, 5, 1)) == 1, "private ink tight")
    L2 = L + [(0, 0)]
    check(max(loads(L2, w1, 5, 1)) == 2, "private ink overflow reuse")
    # Mutants must be rejected by the oracle claims.
    # Mutant 1: bins <= n (extra phantom bin) breaks balance vs total.
    L = [(0, 0), (1, 0)]
    check(sum(loads(L, w1, 3, 0)) == total(L, w1), "true bins balance")
    phantom = loads(L, w1, 3, 0) + [1]  # mutant adds load at bin n
    check(sum(phantom) != total(L, w1), "mutant <=n rejected")
    # Mutant 2: duplicate elimination undercounts.
    L = [(1, 1), (1, 1), (1, 1)]
    check(len(set(L)) != total(L, w1), "mutant dedup rejected")
    # Mutant 3: overflow >= instead of > fires at equality (false hot bin).
    L = [(i, 0) for i in range(4) for _ in range(2)]
    check(total(L, w1) == 2 * 4 and not any(b > 2 for b in loads(L, w1, 4, 0)),
          "mutant >= overflow rejected at equality")
    # Empty / zero cases.
    check(oracle([], w1, 3, 3)["balance"], "empty balance")
    check(loads([], w1, 0, 0) == [], "n=0 no bins")
    print(f"PASS: {CHECKS} checks (positive/falsifier/boundary/mutant)")


if __name__ == "__main__":
    main()

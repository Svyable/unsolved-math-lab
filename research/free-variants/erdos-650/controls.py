#!/usr/bin/env python3
"""Independent computational controls for the Erdős 650 Selfridge construction.

For m = 2 and m = 3 this script, from scratch (no Lean, no shared code):
  * builds D = (m^2)! and searches for M > 2m + 2mD avoiding every bad
    prime p > m^2 dividing some q + rD (0 < |q| < m, |r| < m), i.e.
    p does not divide any alpha_{i,j} = M + i + jD;
  * checks the m^2 grid points alpha_{i,j} are distinct and that
    gcd(alpha_{i,j}, alpha_{k,l}) divides i - k for all i, j, k, l;
  * solves alpha_{i,j} | x0 - i for all i, j by generalized CRT;
  * brute-force checks that every multiple of some alpha_{i,j} in the
    open interval (x0 - M, x0 - M + 2N), N = M + m + mD, lies in the
    predicted set {x0 - i} u {x0 + M + jD} of size <= 2m.

Negative / falsifier controls:
  * dropping one predicted value must break the containment check;
  * widening the interval to length 3N must produce a multiple outside
    the predicted set (so the 2N length is really being tested);
  * the same containment with bound 2m - 1 must fail for the predicted
    set itself when it has exactly 2m elements (m = 2 case).

Boundary controls: the claimed bound values at m = 0, 1, 2 are 0, 2, 4.
These are arithmetic checks of the statement shape only; the Lean proof
covers m = 0, 1 via f n <= n and m >= 2 via the construction.

Exits nonzero on any failure.  Safe under `python3 -O` (no bare asserts).
"""

import math
import sys


def check(cond, msg):
    if not cond:
        print(f"FAIL: {msg}", file=sys.stderr)
        sys.exit(1)


def prime_factors(n):
    n = abs(n)
    out = set()
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.add(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out.add(n)
    return out


def bad_primes(m, D):
    bad = set()
    for q in range(-(m - 1), m):
        if q == 0:
            continue
        for r in range(-(m - 1), m):
            for p in prime_factors(q + r * D):
                if p > m * m:
                    bad.add(p)
    return bad


def find_M(m, D):
    bad = bad_primes(m, D)
    M = 2 * m + 2 * m * D + 1
    while True:
        if all((M + i + j * D) % p != 0
               for p in bad for i in range(1, m + 1) for j in range(1, m + 1)):
            return M, bad
        M += 1


def crt_pair(x, mod, a, n):
    """Solve y = x (mod mod), y = a (mod n); requires gcd(mod, n) | a - x."""
    g = math.gcd(mod, n)
    check((a - x) % g == 0, f"CRT incompatibility mod {mod}, {n}")
    # Bezout: u*mod + v*n = g
    u, v = egcd(mod, n)
    y = x + u * mod * ((a - x) // g)
    return y, mod * n // g


def egcd(a, b):
    if b == 0:
        return (1, 0)
    u, v = egcd(b, a % b)
    return (v, u - (a // b) * v)


def multiples_in_interval(alphas, lo, hi):
    """All integers b with lo < b < hi divisible by some alpha."""
    out = set()
    for a in alphas:
        first = (lo // a + 1) * a
        out.update(range(first, hi, a))
    return out


def run_case(m):
    D = math.factorial(m * m)
    M, bad = find_M(m, D)
    grid = {(i, j): M + i + j * D
            for i in range(1, m + 1) for j in range(1, m + 1)}
    alphas = list(grid.values())
    check(len(set(alphas)) == m * m, f"m={m}: grid points not distinct")
    check(M > 2 * m + 2 * m * D, f"m={m}: M not large enough")
    for (i, j), a in grid.items():
        for (k, l), b in grid.items():
            check((i - k) % math.gcd(a, b) == 0,
                  f"m={m}: gcd({a},{b}) does not divide {i-k}")
    # Generalized CRT for x0 = i (mod alpha_{i,j}).
    x0, mod = 0, 1
    for (i, j), a in sorted(grid.items()):
        x0, mod = crt_pair(x0, mod, i, a)
    for (i, j), a in grid.items():
        check((x0 - i) % a == 0, f"m={m}: alpha_{i},{j} does not divide x0-i")
    # Shift x0 up so the interval starts >= 1 (period = lcm of alphas = mod).
    x0 %= mod
    while x0 - M < 1:
        x0 += mod
    N = M + m + m * D
    check(max(alphas) == N, f"m={m}: max alpha != N")
    predicted = {x0 - i for i in range(1, m + 1)} | \
                {x0 + M + j * D for j in range(1, m + 1)}
    check(len(predicted) <= 2 * m, f"m={m}: predicted set too large")
    found = multiples_in_interval(alphas, x0 - M, x0 - M + 2 * N)
    check(found <= predicted,
          f"m={m}: multiples outside predicted set: {sorted(found - predicted)}")
    check(len(found) <= 2 * m, f"m={m}: too many multiples")
    # Negative control 1: dropping a found predicted value breaks containment.
    if found:
        dropped = predicted - {min(found)}
        check(not found <= dropped,
              f"m={m}: negative control 1 did not fail as expected")
    # Negative control 2: interval of length 3N escapes the predicted set.
    found3 = multiples_in_interval(alphas, x0 - M, x0 - M + 3 * N)
    check(not found3 <= predicted,
          f"m={m}: negative control 2 (3N interval) did not fail as expected")
    print(f"m={m}: D={D} M={M} bad_primes={sorted(bad)} "
          f"|A|={len(alphas)} multiples_in_2N={len(found)} <= {2*m} OK")
    return len(predicted)


def main():
    # Boundary statement-shape controls.
    check(2 * 0 == 0 and 2 * 1 == 2 and 2 * 2 == 4, "boundary bound values")
    pred2 = run_case(2)
    check(pred2 == 4, "m=2: predicted set should have exactly 2m=4 elements")
    # Falsifier: bound 2m-1 = 3 cannot cover the predicted set at m=2.
    check(pred2 > 2 * 2 - 1, "m=2: 2m-1 falsifier control")
    run_case(3)
    print("all controls passed")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Checker for the Erdos 460 Nat-scaled excess/owner-location core.

Independent reimplementation (no shared code with the Lean file).
Positive, falsifier, and boundary controls. Every check raises
explicitly -- no bare `assert`, so `python3 -O` cannot strip it.

LABEL: COMPUTATIONAL. This verifies finite instances of the exact
statements proved in ExcessBridge.lean; it proves nothing analytic
about Erdos 460.
"""
import itertools
import pathlib
import random
import sys
from fractions import Fraction

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def expect_reject(fn, msg):
    """Falsifier control: fn must raise; silence is a failure."""
    global CHECKS
    CHECKS += 1
    try:
        fn()
    except AssertionError:
        return
    raise AssertionError("falsifier was NOT rejected: " + msg)


def total(xs):
    return sum(xs)


def excess(T, xs):
    return sum(max(x - T, 0) for x in xs)


def claim_total_le_cap(T, xs):
    """The excess-free (constant-1 transfer shaped) claim."""
    check(total(xs) <= len(xs) * T,
          f"total {total(xs)} > cap mass {len(xs) * T} for T={T} xs={xs}")


def claim_excess_le(T, E, xs):
    check(excess(T, xs) <= E,
          f"excess {excess(T, xs)} > E={E} for T={T} xs={xs}")


def verify_instance(T, B, xs):
    n = len(xs)
    # (1) decomposition
    check(total(xs) <= n * T + excess(T, xs),
          f"decomposition fails T={T} xs={xs}")
    # (2) forcing, at every E below/above the true excess
    for E in range(0, excess(T, xs) + 2):
        if n * T + E < total(xs):
            check(E < excess(T, xs), f"forcing fails T={T} E={E} xs={xs}")
        if excess(T, xs) <= E:
            check(total(xs) <= n * T + E, f"cap form fails T={T} E={E} xs={xs}")
    # (3) owner location
    if n * B < excess(T, xs):
        check(any(x - T > B and x > T + B for x in xs),
              f"owner location fails T={T} B={B} xs={xs}")
    # (3') dichotomy: exactly one branch
    thin = all(x <= T + B for x in xs)
    located = any(x > T + B for x in xs)
    check(thin != located, f"dichotomy not exclusive T={T} B={B} xs={xs}")
    if thin:
        check(excess(T, xs) <= n * B, f"thin excess bound fails T={T} B={B} xs={xs}")
    # (4) sharpness / boundary
    if all(x >= T for x in xs):
        check(total(xs) == n * T + excess(T, xs),
              f"saturated equality fails T={T} xs={xs}")
    if all(x <= T for x in xs):
        check(excess(T, xs) == 0, f"sub-cap excess nonzero T={T} xs={xs}")


def main():
    # ---- positive controls: the Lean witnesses, recomputed ----
    check(total([10, 25, 3]) == 38, "witness total")
    check(excess(10, [10, 25, 3]) == 15, "witness excess")
    check(excess(10, [10, 10, 10]) == 0, "witness zero excess")
    check(any(x > 10 + 4 for x in [10, 25, 3]), "witness located owner")

    # ---- exhaustive small instances ----
    for n in range(0, 5):
        for xs in itertools.product(range(0, 5), repeat=n):
            for T in range(0, 5):
                for B in range(0, 4):
                    verify_instance(T, B, list(xs))

    # ---- randomized larger instances (fixed seed, reproducible) ----
    rng = random.Random(460)
    for _ in range(500):
        n = rng.randrange(0, 60)
        xs = [rng.randrange(0, 500) for _ in range(n)]
        verify_instance(rng.randrange(0, 200), rng.randrange(0, 100), xs)

    # ---- non-uniform thresholds (the actual H_a shape), exact rationals ----
    # sum_a H_a <= sum_a t_a + sum_a (H_a - t_a)_+  for t_a = c/a shape.
    for trial in range(200):
        m = rng.randrange(1, 40)
        c = Fraction(rng.randrange(1, 1000), rng.randrange(1, 50))
        thresholds = [c / a for a in range(1, m + 1)]
        charges = [Fraction(rng.randrange(0, 2000), rng.randrange(1, 50))
                   for _ in range(m)]
        exc = sum(max(h - t, Fraction(0)) for h, t in zip(charges, thresholds))
        check(sum(charges) <= sum(thresholds) + exc,
              f"non-uniform decomposition fails trial={trial}")
        if all(h >= t for h, t in zip(charges, thresholds)):
            check(sum(charges) == sum(thresholds) + exc,
                  f"non-uniform saturated equality fails trial={trial}")

    # ---- falsifier controls: claims that MUST be rejected ----
    # Excess-free cap claim (the shape Y13/Y37 kill at constant 1):
    expect_reject(lambda: claim_total_le_cap(10, [10, 25, 3]),
                  "total <= n*T without excess")
    # Excess bound one below the truth:
    expect_reject(lambda: claim_excess_le(10, 14, [10, 25, 3]),
                  "excess <= 14 when excess = 15")
    # Located-owner denial when excess > n*B:
    expect_reject(
        lambda: check(all(x <= 10 + 4 for x in [10, 25, 3]),
                      "no owner above T+B"),
        "ownerless excess denial")
    # Strictness falsifier: total == n*T + E does NOT force excess > E.
    # Saturated xs=[15], T=10, E=5: total = 15 = 10 + 5, excess = 5 = E.
    check(total([15]) == 1 * 10 + 5 and excess(10, [15]) == 5,
          "strictness boundary instance")
    expect_reject(lambda: check(5 < excess(10, [15]), "excess > E at equality"),
                  "non-strict forcing at equality")

    # ---- boundary controls ----
    verify_instance(0, 0, [])            # empty owner set
    verify_instance(10, 0, [10])         # single owner exactly at cap
    verify_instance(10, 0, [11])         # single owner one above cap, B=0
    verify_instance(0, 0, [0, 0, 0])     # zero cap, zero charges
    check(excess(10, []) == 0 and total([]) == 0, "empty sums")
    check(excess(10, [11]) == 1, "unit excess")
    # B large enough that thin branch must hold:
    check(all(x <= 10 + 100 for x in [10, 25, 3]), "large-B thin branch")

    # ---- source hygiene: Lean core really is core-only, sorry-free ----
    src = pathlib.Path(__file__).with_name("ExcessBridge.lean").read_text()
    for token in ("import Mathlib", "native_decide", "axiom "):
        check(token not in src, f"forbidden token in Lean source: {token}")
    body = "\n".join(line for line in src.splitlines()
                     if not line.strip().startswith("--"))
    # 'sorry' may appear only inside the header comment block.
    code = body.split("-/", 1)[-1] if "-/" in body else body
    check("sorry" not in code, "sorry in Lean code body")

    print(f"OK: {CHECKS} checks passed "
          f"(positive + falsifier + boundary, seed 460)")
    return 0


if __name__ == "__main__":
    sys.exit(main())

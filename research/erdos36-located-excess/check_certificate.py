#!/usr/bin/env python3
"""Exact checker for located excess certificates (Erdos #36 spine).

All arithmetic is exact (int / Fraction); no floats anywhere.
Controls: positive (uniform #36 instance, exhaustive small n, SOS slack),
falsifier (perturbed profile / negative weight / oversized slack / cap
below the certified bound must be rejected), boundary (n=1, SOS equality).
Guards are explicit raises so the checker also fails loudly under `python3 -O`.
"""
from fractions import Fraction
from itertools import combinations


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def check_certificate(profile, weights, slack, moment, cap):
    """Verify one located excess certificate; return the certified bound.

    Mirrors LocatedExcess.certificate_sound: if every profile entry is at
    most `cap` and moment + sum(v^2) <= sum(w_i o_i), then
    moment + sum(v^2) <= cap * sum(w_i). Returns Fraction(moment+slack, W).
    """
    require(len(profile) == len(weights), "profile/weight length mismatch")
    require(all(isinstance(x, int) and x >= 0 for x in profile),
            "profile entries must be nonnegative integers")
    require(all(isinstance(w, int) and w >= 0 for w in weights),
            "weights must be nonnegative integers")
    require(all(isinstance(v, int) for v in slack), "slack values must be integers")
    require(isinstance(moment, int) and moment >= 0, "moment must be a nonnegative integer")
    require(isinstance(cap, int) and cap >= 0, "cap must be a nonnegative integer")
    require(all(x <= cap for x in profile), "cap does not bound the profile")
    dot = sum(w * o for w, o in zip(weights, profile))
    sos = sum(v * v for v in slack)
    require(moment + sos <= dot,
            f"moment inequality fails: {moment}+{sos} > {dot}")
    total_weight = sum(weights)
    require(total_weight > 0, "total weight must be positive")
    require(moment + sos <= cap * total_weight, "certified bound violated")
    return Fraction(moment + sos, total_weight)


def overlap_profile(n, A):
    """o_k = #{(a,b) in A x B : a-b = k} for k = -(2n-1)..(2n-1), B complement."""
    universe = set(range(1, 2 * n + 1))
    require(len(A) == n and A <= universe, "A must be an n-subset of [2n]")
    B = universe - A
    shifts = list(range(-(2 * n - 1), 2 * n))
    profile = [sum(1 for a in A for b in B if a - b == k) for k in shifts]
    weights = [0 if k == 0 else 1 for k in shifts]  # trivial shift unweighted
    return shifts, profile, weights


def verify_counting_identity(profile, n):
    require(sum(profile) == n * n, "counting identity sum o_k = n^2 fails")


def uniform_instance(n, A):
    shifts, profile, weights = overlap_profile(n, A)
    verify_counting_identity(profile, n)
    require(sum(weights) == 4 * n - 2, "total weight must be 4n-2")
    cap = max(profile)
    bound = check_certificate(profile, weights, [], n * n, cap)
    require(bound == Fraction(n * n, 4 * n - 2), "uniform bound mismatch")
    require(bound > Fraction(n, 4), "bound must beat n/4")
    require(Fraction(cap) >= bound, "cap below certified bound")
    # Located excess over the threshold floor(n/4): some shift attains it.
    t = n // 4
    located = [(k, o) for k, o in zip(shifts, profile) if o > t]
    require(located, "excess must be located at an explicit shift")
    excess = sum(o - t for o in profile if o > t)
    require(sum(profile) <= t * len(profile) + excess, "excess identity bound fails")
    return cap, bound, located


def expect_reject(fn, label):
    try:
        fn()
    except ValueError:
        return
    raise AssertionError(f"falsifier not rejected: {label}")


def main():
    # Boundary: n=1, A={1}, B={2}; profile over shifts -1,0,1 is [1,0,0].
    cap, bound, located = uniform_instance(1, {1})
    require((cap, bound) == (1, Fraction(1, 2)), "n=1 boundary mismatch")
    require(located == [(-1, 1)], "n=1 excess must locate at shift -1")

    # Positive: exhaustive partitions for n=2,3,4 (counting identity,
    # certificate bound > n/4, located excess) -- finite evidence only.
    checked = 0
    for n in (2, 3, 4):
        for A in combinations(range(1, 2 * n + 1), n):
            uniform_instance(n, set(A))
            checked += 1
    require(checked == 6 + 20 + 70, "exhaustive partition count mismatch")

    # Positive + boundary: SOS slack at equality, 1 + (2^2+1^2) = 3 * (1+1).
    require(check_certificate([3, 3], [1, 1], [2, 1], 1, 3) == Fraction(3),
            "SOS boundary certificate mismatch")

    # Falsifiers: each perturbation must be rejected.
    shifts, profile, weights = overlap_profile(3, {1, 2, 3})
    bad = list(profile)
    bad[0] += 1  # breaks the counting identity / moment equality at cap
    expect_reject(lambda: verify_counting_identity(bad, 3),
                  "perturbed profile breaks counting identity")
    neg = list(weights)
    neg[1] = -1
    expect_reject(lambda: check_certificate(profile, neg, [], 9, max(profile)),
                  "negative weight")
    expect_reject(lambda: check_certificate([3, 3], [1, 1], [3], 1, 3),
                  "oversized SOS slack (1+9 > 6)")
    expect_reject(lambda: check_certificate(profile, weights, [], 9, 0),
                  "cap below profile maximum")
    expect_reject(lambda: check_certificate(profile, weights, [], 10, max(profile)),
                  "moment above weighted charge")

    print(f"PASS boundary n=1 cap={cap} bound={bound} located={located}")
    print(f"PASS exhaustive uniform instance n=2,3,4 partitions={checked}")
    print("PASS SOS slack boundary equality")
    print("PASS falsifiers rejected: perturbed profile, negative weight, "
          "oversized slack, low cap, inflated moment")


if __name__ == "__main__":
    main()

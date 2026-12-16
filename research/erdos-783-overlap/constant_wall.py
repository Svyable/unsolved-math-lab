#!/usr/bin/env python3
"""Exact rational obstruction to squared repair coefficients below four.

This is a finite computational certificate for the written arithmetic family.
The energy scan checks a separate sharp written inequality. These computations
do not constitute a Lean certification or replace its unbounded proof.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, gcd, lcm, prod
import argparse
import json
import random


def check(ok, message):
    if not ok:
        raise ValueError(message)


def threshold_wall(k, t, direct_scan=False):
    """Check A={m+iL}, L=lcm(1,...,k-1), m=Lt+1, N=2m^2-1."""
    check(isinstance(k, int) and k >= 2, "k must be an integer at least two")
    check(isinstance(t, int) and t >= 3 * k, "t must be an integer at least 3k")
    L = lcm(*range(1, k))
    m = L * t + 1
    N = 2 * m * m - 1
    A = tuple(m + i * L for i in range(k))
    mu = sum((Q(1, a) for a in A), Q(0))
    pairs = tuple(combinations(A, 2))
    check(all(gcd(a, b) == 1 for a, b in pairs), "coprimality")
    check(all(a * a <= N for a in A), "all denominators must be small")
    check(mu <= 1, "reciprocal budget")
    check(all(N < 2 * a * b and a * b <= N for a, b in pairs),
          "every pair has exactly one common multiple through N")
    check(all(prod(U) > N for U in combinations(A, 3)),
          "no triple has a common multiple through N")
    # Coprimality and the two threshold certificates imply multiplicity <=2.
    # Thus summing the exact pair intersection counts gives actual excess.
    excess = sum(N // (a * b) for a, b in pairs)
    check(excess == comb(k, 2), "exact pair excess count")
    D = Q(excess, N)
    cost = mu - Q(1, m)
    if k <= 12:
        feasible_costs = []
        for bits in range(1 << k):
            B = tuple(a for i, a in enumerate(A) if bits >> i & 1)
            if all(a * b > N for a, b in combinations(B, 2)):
                feasible_costs.append(sum((Q(1, a) for a in A if a not in B), Q(0)))
        check(min(feasible_costs) == cost, "independent subset optimum")
    if direct_scan:
        actual_excess = sum(max(0, sum(n % a == 0 for a in A) - 1)
                            for n in range(1, N + 1))
        check(actual_excess == excess, "independent divisor scan")
    return {
        "k": k, "t": t, "L": L, "m": m, "N": N, "A": list(A),
        "mu": str(mu), "defect": str(D), "optimal_deletion": str(cost),
        "squared_cost_over_defect": str(cost * cost / D),
        "excess_count": excess, "direct_scan": direct_scan,
    }


def scan_floor_energy():
    """Independently test the stronger (N+1)E<=2*raw_defect by divisor scans."""
    counts = {"families": 0, "positive_energy": 0, "exhaustive": 0,
              "random": 0, "special": 0}
    def one(N, A, kind):
        A = tuple(A)
        check(N > 0 and all(a > 0 for a in A), "positive input")
        check(len(A) == len(set(A)), "distinct denominators")
        check(all(gcd(a, b) == 1 for a, b in combinations(A, 2)), "scan coprimality")
        small = tuple(a for a in A if a * a <= N)
        check(sum((Q(1, a) for a in small), Q(0)) <= 1, "scan local budget")
        E = sum((Q(1, a * b) for a, b in combinations(A, 2) if a * b <= N), Q(0))
        raw = sum(max(0, sum(n % a == 0 for a in A) - 1)
                  for n in range(1, N + 1))
        check((N + 1) * E <= 2 * raw, ("floor-energy", N, A, E, raw))
        counts["families"] += 1
        counts[kind] += 1
        counts["positive_energy"] += E > 0
    # Exhaust all permitted coprime subsets, including the unit denominator.
    for N in range(1, 26):
        def visit(A, next_a, mass):
            one(N, A, "exhaustive")
            for a in range(next_a, N + 1):
                if all(gcd(a, b) == 1 for b in A):
                    new_mass = mass + (Q(1, a) if a * a <= N else 0)
                    if new_mass <= 1:
                        visit(A + (a,), a + 1, new_mass)
        visit((), 1, Q(0))
    # Vary the interval separately from denominator size and include outside terms.
    rng = random.Random(783004)
    for _ in range(1024):
        N = rng.randrange(1, 501)
        pool = list(range(1, min(N + 9, 81)))
        rng.shuffle(pool)
        A, mass = [], Q(0)
        for a in pool:
            if rng.random() < 0.35 and all(gcd(a, b) == 1 for b in A):
                new_mass = mass + (Q(1, a) if a * a <= N else 0)
                if new_mass <= 1:
                    A.append(a)
                    mass = new_mass
        one(N, A, "random")
    # Near-unit small budget with genuine triple/fourfold intersections.
    for N in (1805, 1806, 1807, 3611, 3612, 3613):
        one(N, (2, 3, 7, 43), "special")
    one(28800, (122, 123, 125, 127), "special")
    return counts


def endpoint_controls():
    """N+1 is exact at the energy bridge; N+2 is false at the same inputs."""
    records = []
    for m in (2, 7, 97):
        A = (m, m + 1)
        N = 2 * m * (m + 1) - 1
        E = Q(1, m * (m + 1))
        raw = sum(max(0, sum(n % a == 0 for a in A) - 1)
                  for n in range(1, N + 1))
        check(raw == 1, "endpoint raw defect")
        check((N + 1) * E == 2 * raw, "N+1 endpoint equality")
        check((N + 2) * E > 2 * raw, "N+2 must be rejected")
        records.append({"m": m, "N": N, "energy": str(E), "raw_defect": raw})
    return records


def strict_budget_control():
    """The generic pair-credit lemma needs mass strictly below one."""
    q, C = 1, (1,)
    mass = sum((Q(1, c) for c in C), Q(0))
    credit = sum(q // c for c in C)
    check(mass == 1 and credit > q - 1, "weak mass bound must fail")
    check(sum(q // c for c in ()) <= q - 1, "empty strict-mass control")
    return {"q": q, "C": list(C), "mass": str(mass),
            "credit": credit, "q_minus_one": q - 1, "weak_budget_rejected": True}


def run(full_scan=False):
    fixture = threshold_wall(5, 100, direct_scan=full_scan)
    cost = Q(fixture["optimal_deletion"])
    D = Q(fixture["defect"])
    check(cost * cost > 3 * D, "coefficient-three falsifier")
    fixture["coefficient_three_rejected"] = True
    # This smaller interval is always checked by literal divisor enumeration.
    direct_control = threshold_wall(3, 9, direct_scan=True)
    return {"fixture": fixture, "direct_control": direct_control,
            "floor_energy_scan": scan_floor_energy(),
            "endpoint_controls": endpoint_controls(),
            "strict_budget_control": strict_budget_control()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", action="store_true",
                        help="also enumerate every integer in the five-denominator fixture")
    args = parser.parse_args()
    print(json.dumps(run(args.scan), sort_keys=True))


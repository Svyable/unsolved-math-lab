#!/usr/bin/env python3
"""
Exact checker for Erdos #677-style interval-LCM collisions.

Definitions
-----------
For integers k >= 1 and n >= 0,

    M_k(n) = lcm(n+1, n+2, ..., n+k).

A *disjoint collision* (the object searched for) is a pair of starts
n < m with the same length k, gap g = m - n >= k (so the intervals
[n+1, n+k] and [m+1, m+k] are disjoint), and M_k(n) = M_k(m).

Certificate format (gap / length / start):

    {"length": k, "start": n, "gap": g}        with m = n + g, g >= k.

Everything here is exact integer arithmetic.  Three independent routes
to divisibility are cross-checked against each other on every call:

  1. direct:      A | B  iff  B % A == 0, with A, B the exact LCMs;
  2. gcd (bulk):  A | B  iff  A // gcd(A, B) == 1;
  3. gcd (site):  A | B  iff  gcd(x, B) == x for every site x of the
                  first interval (since A = lcm of its sites).

Route 3 is the "bidirectional gcd equivalence": it is run in both
directions, and any disagreement with route 1 raises AssertionError
rather than being reported as a result.

Prime-power route: A | B iff for every prime p, v_p(A) <= v_p(B).
The maximal prime power q = p^{v_p(A)} is attained at some site of the
first interval (its "owner"); if v_p(A) > v_p(B) then q is a *missing*
prime power in that direction.  `first_missing` is the missing prime
power with smallest prime p (the full list, sorted by p, is also
returned, so smallest-q can be read off too).

Factorisation (needed only for the prime-power route) is exact for
sites < 2^64: deterministic Miller-Rabin for < 2^64 plus Pollard rho.
The direct/gcd routes have no size restriction.
"""

from __future__ import annotations

import argparse
import json
import math
import random
from dataclasses import dataclass, field

__all__ = [
    "interval",
    "M",
    "factorize",
    "maximal_prime_powers",
    "missing_prime_powers",
    "check_pair",
    "check_certificate",
    "site_divisor_constraints",
    "controls",
]


# ----------------------------------------------------------------------
# Basics
# ----------------------------------------------------------------------

def _validate(k: int, n: int) -> None:
    if not isinstance(k, int) or not isinstance(n, int):
        raise TypeError("k and n must be integers")
    if k < 1:
        raise ValueError("length k must be >= 1")
    if n < 0:
        raise ValueError("start n must be >= 0")


def interval(k: int, n: int) -> list[int]:
    """Sites n+1 .. n+k."""
    _validate(k, n)
    return list(range(n + 1, n + k + 1))


def M(k: int, n: int) -> int:
    """M_k(n) = lcm(n+1, ..., n+k), exact."""
    _validate(k, n)
    return math.lcm(*range(n + 1, n + k + 1))


# ----------------------------------------------------------------------
# Exact factorisation for x < 2^64 (Miller-Rabin + Pollard rho)
# ----------------------------------------------------------------------

_SMALL_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
# Deterministic Miller-Rabin bases for x < 2^64.
_MR_BASES_64 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]


def _is_prime(x: int) -> bool:
    if x < 2:
        return False
    for p in _SMALL_PRIMES:
        if x % p == 0:
            return x == p
    d, r = x - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in _MR_BASES_64:
        if a % x == 0:
            continue
        y = pow(a, d, x)
        if y in (1, x - 1):
            continue
        for _ in range(r - 1):
            y = (y * y) % x
            if y == x - 1:
                break
        else:
            return False
    return True


def _pollard_rho(x: int, rng: random.Random) -> int:
    if x % 2 == 0:
        return 2
    if x % 3 == 0:
        return 3
    while True:
        c = rng.randrange(1, x)
        f = lambda v: (v * v + c) % x  # noqa: E731
        tortoise = rng.randrange(x)
        hare = f(tortoise)
        d = 1
        while d == 1:
            tortoise = f(tortoise)
            hare = f(f(hare))
            d = math.gcd(abs(tortoise - hare), x)
        if d != x:
            return d


def factorize(x: int) -> dict[int, int]:
    """Exact prime factorisation {p: exponent} for 1 <= x < 2^64."""
    if x < 1:
        raise ValueError("can only factorise positive integers")
    if x >= 1 << 64:
        raise ValueError("factorize is certified exact only for x < 2^64")
    out: dict[int, int] = {}
    rng = random.Random(0x677)  # fixed seed: reproducible splits

    def rec(v: int) -> None:
        if v == 1:
            return
        if _is_prime(v):
            out[v] = out.get(v, 0) + 1
            return
        d = _pollard_rho(v, rng)
        rec(d)
        rec(v // d)

    rec(x)
    # Self-audit: the factorisation must multiply back to x.
    prod = 1
    for p, e in out.items():
        prod *= p ** e
    assert prod == x, f"factorisation audit failed for {x}"
    return dict(sorted(out.items()))


# ----------------------------------------------------------------------
# Maximal prime powers and missing prime powers
# ----------------------------------------------------------------------

@dataclass
class PrimePower:
    prime: int
    exponent: int          # v_p(M_k(n))
    q: int                 # p ** exponent
    owners: list[int]      # sites attaining the maximal exponent

    def to_dict(self) -> dict:
        return {
            "prime": self.prime,
            "exponent": self.exponent,
            "q": self.q,
            "owners": self.owners,
        }


def maximal_prime_powers(k: int, n: int) -> dict[int, PrimePower]:
    """For each prime p | M_k(n): maximal q = p^{v_p(M_k(n))} and owners."""
    best: dict[int, PrimePower] = {}
    for x in interval(k, n):
        for p, e in factorize(x).items():
            cur = best.get(p)
            if cur is None or e > cur.exponent:
                best[p] = PrimePower(p, e, p ** e, [x])
            elif e == cur.exponent:
                cur.owners.append(x)
    return dict(sorted(best.items()))


def missing_prime_powers(
    k_src: int, n_src: int, k_dst: int, n_dst: int
) -> list[dict]:
    """
    Maximal prime powers of M_{k_src}(n_src) that do NOT divide
    M_{k_dst}(n_dst), sorted by prime ascending.

    Empty iff M_{k_src}(n_src) | M_{k_dst}(n_dst) (prime-power route).
    Each entry records the source exponent/owners and the (smaller)
    exponent available in the target.
    """
    src = maximal_prime_powers(k_src, n_src)
    dst = maximal_prime_powers(k_dst, n_dst)
    missing = []
    for p, pp in src.items():
        e_dst = dst[p].exponent if p in dst else 0
        if pp.exponent > e_dst:
            missing.append(
                {
                    "prime": p,
                    "q_source": pp.q,
                    "exponent_source": pp.exponent,
                    "owners_source": pp.owners,
                    "exponent_target": e_dst,
                    "q_target": p ** e_dst,
                    "owners_target": dst[p].owners if p in dst else [],
                }
            )
    return missing


# ----------------------------------------------------------------------
# Site-divisor (gap-band) constraints
# ----------------------------------------------------------------------

def site_divisor_constraints(k: int, n: int, m: int) -> dict:
    """
    Necessary conditions for M_k(n) = M_k(m) with m > n, from sites.

    Let g = m - n.  A maximal prime power q of the first interval has
    an owner site x in [n+1, n+k]; if q | M_k(m) then q divides some
    site y in [m+1, m+k].  Hence q | (y - x), where the difference
    y - x lies in the difference band

        D = {g-k+1, ..., g+k-1}.

    In particular, when the intervals are disjoint (g >= k, so y != x
    and every difference is positive), q <= g + k - 1, and q must
    divide at least one integer of D.  Symmetrically for maximal
    prime powers of the second interval.  So for g << n every site of
    both intervals must have all its prime-power parts <= g+k-1 --
    in particular neither interval can contain a prime > g+k-1.
    This is the gap-band candidate filter: it is necessary, not
    sufficient, and is used only to reject candidates, never to
    certify equality.
    """
    _validate(k, n)
    _validate(k, m)
    g = m - n
    band = list(range(g - k + 1, g + k))  # g-k+1 .. g+k-1 inclusive
    bound = g + k - 1

    def audit(kk: int, nn: int) -> list[dict]:
        rows = []
        for p, pp in maximal_prime_powers(kk, nn).items():
            multiples_in_band = [d for d in band if d != 0 and d % pp.q == 0]
            rows.append(
                {
                    "prime": p,
                    "q": pp.q,
                    "owners": pp.owners,
                    "q_le_bound": pp.q <= bound,
                    "band_multiples": multiples_in_band,
                    "passes": bool(multiples_in_band) and pp.q <= bound,
                }
            )
        return rows

    fwd = audit(k, n)
    rev = audit(k, m)
    return {
        "length": k,
        "start": n,
        "gap": g,
        "difference_band": band,
        "prime_power_bound": bound,
        "disjoint": g >= k,
        "forward": fwd,
        "reverse": rev,
        # Only meaningful as a rejection filter when disjoint; for
        # overlapping intervals x = y is possible and q may exceed
        # the bound legitimately.
        "passes_filter": all(r["passes"] for r in fwd + rev) if g >= k else None,
        "max_q_forward": max((r["q"] for r in fwd), default=1),
        "max_q_reverse": max((r["q"] for r in rev), default=1),
    }


# ----------------------------------------------------------------------
# The pair checker
# ----------------------------------------------------------------------

@dataclass
class PairReport:
    length: int
    start: int
    gap: int
    length2: int
    start2: int
    disjoint: bool
    equal: bool
    divides_forward: bool    # M_k(n) | M_{k2}(m)
    divides_reverse: bool    # M_{k2}(m) | M_k(n)
    verdict: str
    lcm_start: int
    lcm_start2: int
    first_missing_forward: dict | None = None   # in M_k(n), not in M_k2(m)
    first_missing_reverse: dict | None = None
    missing_forward: list = field(default_factory=list)
    missing_reverse: list = field(default_factory=list)
    gcd_routes_agree: bool = True
    prime_power_route_agrees: bool = True

    def certificate(self) -> dict:
        """Gap/length/start certificate (same-length pairs only)."""
        return {"length": self.length, "start": self.start, "gap": self.gap}

    def to_dict(self) -> dict:
        return {
            "length": self.length,
            "start": self.start,
            "gap": self.gap,
            "length2": self.length2,
            "start2": self.start2,
            "disjoint": self.disjoint,
            "equal": self.equal,
            "divides_forward": self.divides_forward,
            "divides_reverse": self.divides_reverse,
            "verdict": self.verdict,
            "lcm_start": str(self.lcm_start),
            "lcm_start2": str(self.lcm_start2),
            "first_missing_forward": self.first_missing_forward,
            "first_missing_reverse": self.first_missing_reverse,
            "missing_forward": self.missing_forward,
            "missing_reverse": self.missing_reverse,
            "gcd_routes_agree": self.gcd_routes_agree,
            "prime_power_route_agrees": self.prime_power_route_agrees,
            "certificate": self.certificate(),
        }


def check_pair(k: int, n: int, m: int, k2: int | None = None) -> PairReport:
    """
    Exact check of the pair (k, n) vs (k2, m); k2 defaults to k.

    Verdicts:
      DISJOINT_COLLISION        same k, disjoint, equal  (the target)
      EQUAL_BUT_OVERLAPPING     same k, equal, gap < k   (rejected)
      UNEQUAL_LENGTH_EQUALITY   k != k2, equal           (rejected)
      ONE_WAY_DIVISIBILITY      exactly one direction divides
      NOT_EQUAL                 neither direction divides
    """
    if k2 is None:
        k2 = k
    _validate(k, n)
    _validate(k2, m)
    A, B = M(k, n), M(k2, m)

    # Route 1: direct.
    div_fwd_direct = (B % A == 0)
    div_rev_direct = (A % B == 0)

    # Route 2: bulk gcd.
    g = math.gcd(A, B)
    div_fwd_bulk = (A // g == 1)
    div_rev_bulk = (B // g == 1)

    # Route 3: site-wise gcd, both directions.  A | B iff every site
    # x of the first interval satisfies gcd(x, B) == x, i.e. x | B.
    # Note x | B does NOT require a single site of the second
    # interval to be a multiple of x: x's prime-power parts may be
    # owned by different sites (split-owner case, see controls).
    div_fwd_site = all(math.gcd(x, B) == x for x in interval(k, n))
    div_rev_site = all(math.gcd(y, A) == y for y in interval(k2, m))

    gcd_agree = (
        div_fwd_direct == div_fwd_bulk == div_fwd_site
        and div_rev_direct == div_rev_bulk == div_rev_site
    )
    assert gcd_agree, (
        f"gcd/direct route disagreement for (k={k},n={n}) vs "
        f"(k2={k2},m={m}): direct=({div_fwd_direct},{div_rev_direct}) "
        f"bulk=({div_fwd_bulk},{div_rev_bulk}) "
        f"site=({div_fwd_site},{div_rev_site})"
    )

    # Route 4: prime powers (only when sites are factorable exactly).
    missing_fwd: list[dict] = []
    missing_rev: list[dict] = []
    pp_agree = True
    if max(n + k, m + k2) < (1 << 64):
        missing_fwd = missing_prime_powers(k, n, k2, m)
        missing_rev = missing_prime_powers(k2, m, k, n)
        pp_agree = (
            (not missing_fwd) == div_fwd_direct
            and (not missing_rev) == div_rev_direct
        )
        assert pp_agree, (
            f"prime-power route disagreement for (k={k},n={n}) vs "
            f"(k2={k2},m={m})"
        )

    equal = (A == B)
    assert equal == (div_fwd_direct and div_rev_direct)
    disjoint = (m >= n + k) or (n >= m + k2)

    if equal and k != k2:
        verdict = "UNEQUAL_LENGTH_EQUALITY"
    elif equal and disjoint:
        verdict = "DISJOINT_COLLISION"
    elif equal:
        verdict = "EQUAL_BUT_OVERLAPPING"
    elif div_fwd_direct != div_rev_direct:
        verdict = "ONE_WAY_DIVISIBILITY"
    else:
        verdict = "NOT_EQUAL"

    return PairReport(
        length=k,
        start=n,
        gap=m - n,
        length2=k2,
        start2=m,
        disjoint=disjoint,
        equal=equal,
        divides_forward=div_fwd_direct,
        divides_reverse=div_rev_direct,
        verdict=verdict,
        lcm_start=A,
        lcm_start2=B,
        first_missing_forward=missing_fwd[0] if missing_fwd else None,
        first_missing_reverse=missing_rev[0] if missing_rev else None,
        missing_forward=missing_fwd,
        missing_reverse=missing_rev,
        gcd_routes_agree=gcd_agree,
        prime_power_route_agrees=pp_agree,
    )


def check_certificate(cert: dict) -> PairReport:
    """Verify a {"length": k, "start": n, "gap": g} certificate."""
    k, n, g = int(cert["length"]), int(cert["start"]), int(cert["gap"])
    return check_pair(k, n, n + g)


# ----------------------------------------------------------------------
# Controls
# ----------------------------------------------------------------------

def controls() -> dict:
    """
    Four controls that must all be *rejected* as disjoint collisions,
    each for a different reason, plus route-agreement audits.

    1. Overlapping equal-LCM: M_7(2) = M_7(3) = 2520, gap 1 < 7.
    2. One-way divisibility (disjoint): M_7(0) = 420 divides
       M_7(7) = 360360, gap 7, but not conversely; first missing
       prime power in the reverse direction is reported.
    3. Split-owner: M_7(3) = 2520 divides M_7(11) = 1113840.
       Site x = 10 of the first interval has no multiple among the
       second interval's sites 12..18, yet 10 | M_7(11) because its
       prime-power parts are owned by different sites: 2 by the even
       sites, 5 by site 15.  A checker that demanded a single owner
       site per x would wrongly reject this divisibility.
    4. Unequal-length equality (disjoint): M_7(0) = 420 = M_2(19)
       = lcm(20, 21).  Equal and disjoint, but lengths differ.
    """
    out: dict = {}

    r1 = check_pair(7, 2, 3)
    assert r1.equal and not r1.disjoint
    assert r1.verdict == "EQUAL_BUT_OVERLAPPING", r1
    out["overlapping_equal_rejected"] = r1.to_dict()

    r2 = check_pair(7, 0, 7)
    assert r2.disjoint and r2.divides_forward and not r2.divides_reverse
    assert not r2.equal and r2.verdict == "ONE_WAY_DIVISIBILITY", r2
    assert r2.first_missing_forward is None
    assert r2.first_missing_reverse is not None
    out["one_way_divisibility_rejected"] = r2.to_dict()

    r3 = check_pair(7, 3, 11)
    assert r3.disjoint and r3.divides_forward and not r3.equal, r3
    x = 10
    second_sites = interval(7, 11)
    assert x in interval(7, 3)
    assert all(y % x != 0 for y in second_sites), "x must have no owner site"
    assert r3.lcm_start2 % x == 0, "yet x must divide the second LCM"
    owners = {
        str(p ** e): [y for y in second_sites if y % (p ** e) == 0]
        for p, e in factorize(x).items()
    }
    assert owners == {"2": [12, 14, 16, 18], "5": [15]}, owners
    d3 = r3.to_dict()
    d3["split_owner_site"] = x
    d3["split_owner_prime_power_owners"] = owners
    out["split_owner"] = d3

    r4 = check_pair(7, 0, 19, k2=2)
    assert r4.equal and r4.disjoint and r4.length != r4.length2
    assert r4.verdict == "UNEQUAL_LENGTH_EQUALITY", r4
    out["unequal_length_equality_rejected"] = r4.to_dict()

    # Gap-band filter sanity: the one-way pair (7, 0, 7) has gap 7,
    # bound g+k-1 = 13, but M_7(7) has maximal prime power 13 > 13?
    # No: 13 <= 13 passes the bound; the prime 11 (site 11) must
    # divide a difference in D = {1..13}: 11 itself is in D, so it
    # passes too.  The filter is necessary-not-sufficient, and this
    # pair (divisibility one way, not equality) is the witness.
    # A genuinely filtered example: (k=7, n=100, m=107): site 101 is
    # prime > 13, so the filter must reject equality outright.
    s_pass = site_divisor_constraints(7, 0, 7)
    s_reject = site_divisor_constraints(7, 100, 107)
    assert s_reject["passes_filter"] is False
    assert check_pair(7, 100, 107).verdict != "DISJOINT_COLLISION"
    out["gap_band_filter_example_passes_but_not_equal"] = {
        "length": 7, "start": 0, "gap": 7,
        "passes_filter": s_pass["passes_filter"],
        "prime_power_bound": s_pass["prime_power_bound"],
        "verdict": r2.verdict,
    }
    out["gap_band_filter_example_rejects"] = {
        "length": 7, "start": 100, "gap": 7,
        "passes_filter": s_reject["passes_filter"],
        "prime_power_bound": s_reject["prime_power_bound"],
        "max_q_forward": s_reject["max_q_forward"],
        "max_q_reverse": s_reject["max_q_reverse"],
    }
    return out


# ----------------------------------------------------------------------
# CLI
# ----------------------------------------------------------------------

def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[1])
    sub = ap.add_subparsers(dest="cmd", required=True)

    sub.add_parser("controls", help="run the four rejection controls")

    p_check = sub.add_parser("check", help="check (k,n) vs (k2,m)")
    p_check.add_argument("k", type=int)
    p_check.add_argument("n", type=int)
    p_check.add_argument("m", type=int)
    p_check.add_argument("--k2", type=int, default=None)

    p_cert = sub.add_parser("certificate", help="verify gap/length/start")
    p_cert.add_argument("length", type=int)
    p_cert.add_argument("start", type=int)
    p_cert.add_argument("gap", type=int)

    p_site = sub.add_parser("site-constraints", help="gap-band filter audit")
    p_site.add_argument("k", type=int)
    p_site.add_argument("n", type=int)
    p_site.add_argument("m", type=int)

    args = ap.parse_args()
    if args.cmd == "controls":
        result = controls()
    elif args.cmd == "check":
        result = check_pair(args.k, args.n, args.m, k2=args.k2).to_dict()
    elif args.cmd == "certificate":
        result = check_certificate(
            {"length": args.length, "start": args.start, "gap": args.gap}
        ).to_dict()
    elif args.cmd == "site-constraints":
        result = site_divisor_constraints(args.k, args.n, args.m)
    else:  # pragma: no cover
        raise AssertionError(args.cmd)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

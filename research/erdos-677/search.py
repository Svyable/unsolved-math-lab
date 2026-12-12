#!/usr/bin/env python3
"""
Search for disjoint interval-LCM collisions, Erdos #677 piece B.

Object: M_k(n) = lcm(n+1, ..., n+k); a disjoint collision is
n < m, gap g = m - n >= k, same k, M_k(n) = M_k(m).
Certificate format: {"length": k, "start": n, "gap": g}.

Method (fingerprint + exact verification, no false negatives)
-------------------------------------------------------------
For each k and each start n in [0, N) compute the exact integer
M_k(n) (C-implemented math.lcm) and store only the 61-bit
fingerprint f(n) = M_k(n) mod (2^61 - 1) in a uint64 array.
Equal LCMs have equal fingerprints, so sorting the fingerprints
groups every potentially-equal pair of starts together; a start
whose fingerprint is unique cannot collide with any other searched
start.  For every multi-start fingerprint group the exact LCMs are
recomputed and grouped by exact value, so fingerprint collisions
(false positives) are discarded exactly, and any disjoint exact
equality is additionally cross-checked with checker.check_pair
(direct / bulk-gcd / site-gcd / prime-power routes).

Bounds are reported exactly as searched: both starts lie in
[0, N).  A timeout or a bounded search is neither a proof of
nonexistence nor evidence about starts >= N.

Gap-band candidate filtering (site divisor constraints)
-------------------------------------------------------
If M_k(n) = M_k(n+g) with g >= k, every maximal prime power q of
either interval divides a site of the other interval and its owner
site in its own, hence q divides a difference in the band
{g-k+1, ..., g+k-1} and in particular q <= g+k-1 =: B.  Therefore
every site t in the union [n+1, n+g+k] (length B+1) must satisfy
Q(t) <= B, where Q(t) is the largest prime-power part of t.
`gap_band_stats` counts, exactly, how many starts n in a bounded
range survive this necessary condition for each B (equivalently
each (k, g) with g+k-1 = B).  The full per-pair filter, including
"q divides some band difference", is checker.site_divisor_constraints.
"""

from __future__ import annotations

import argparse
import json
import math
import multiprocessing as mp
import platform
import sys
import time
from pathlib import Path

import numpy as np

import checker

FINGERPRINT_MODULUS = (1 << 61) - 1  # Mersenne prime


# ----------------------------------------------------------------------
# Fingerprint search for one k
# ----------------------------------------------------------------------

def search_k(task: tuple[int, int]) -> dict:
    k, n_max = task
    t0 = time.time()
    lcm = math.lcm
    modulus = FINGERPRINT_MODULUS
    fingerprints = np.empty(n_max, dtype=np.uint64)
    for n in range(n_max):
        fingerprints[n] = lcm(*range(n + 1, n + k + 1)) % modulus
    t_fingerprint = time.time() - t0

    order = np.argsort(fingerprints)
    sorted_fp = fingerprints[order]
    del fingerprints
    # Positions i where sorted_fp[i] == sorted_fp[i+1].
    eq_pos = np.flatnonzero(sorted_fp[1:] == sorted_fp[:-1])
    del sorted_fp

    # Merge consecutive eq positions into groups [s, e] in sorted order.
    groups: list[tuple[int, int]] = []
    for pos in eq_pos.tolist():
        if groups and pos == groups[-1][1]:
            groups[-1] = (groups[-1][0], pos + 1)
        else:
            groups.append((pos, pos + 1))

    exact_equal_groups = []       # {lcm, starts} with >= 2 starts
    fingerprint_only_groups = 0   # fingerprint collision, exact values differ
    disjoint_hits = []            # certificates + checker verdicts
    equal_pairs = 0
    overlapping_equal_pairs = 0
    disjoint_equal_pairs = 0

    for s, e in groups:
        starts = sorted(order[s : e + 1].tolist())
        by_value: dict[int, list[int]] = {}
        for n in starts:
            by_value.setdefault(checker.M(k, n), []).append(n)
        if all(len(v) == 1 for v in by_value.values()):
            fingerprint_only_groups += 1
            continue
        for value, ss in by_value.items():
            if len(ss) < 2:
                continue
            exact_equal_groups.append({"lcm": str(value), "starts": ss})
            for i, n in enumerate(ss):
                for m in ss[i + 1 :]:
                    equal_pairs += 1
                    if m - n >= k:
                        disjoint_equal_pairs += 1
                        report = checker.check_pair(k, n, m)
                        assert report.verdict == "DISJOINT_COLLISION", report
                        disjoint_hits.append(
                            {
                                "certificate": report.certificate(),
                                "lcm": str(value),
                                "verdict": report.verdict,
                            }
                        )
                    else:
                        overlapping_equal_pairs += 1

    exact_equal_groups.sort(key=lambda d: d["starts"][0])
    return {
        "length": k,
        "starts_searched": n_max,
        "start_range": [0, n_max - 1],
        "fingerprint_groups_multi_start": len(groups),
        "fingerprint_only_groups": fingerprint_only_groups,
        "exact_equal_groups": exact_equal_groups,
        "exact_equal_pairs": equal_pairs,
        "overlapping_equal_pairs": overlapping_equal_pairs,
        "disjoint_equal_pairs": disjoint_equal_pairs,
        "disjoint_hits": disjoint_hits,
        "seconds_fingerprint": round(t_fingerprint, 3),
        "seconds_total": round(time.time() - t0, 3),
    }


# ----------------------------------------------------------------------
# Gap-band candidate filtering statistics
# ----------------------------------------------------------------------

def _primes_upto(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, int(limit ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p :: p] = b"\x00" * len(sieve[p * p :: p])
    return [i for i in range(limit + 1) if sieve[i]]


def gap_band_stats(n_max: int, ks: list[int], gap_max: int) -> dict:
    """
    Exact survivor counts for the necessary condition Q(t) <= B on
    the whole union window, B = g+k-1, starts n in [0, n_max),
    gaps k <= g <= gap_max.

    Q(t) = max prime-power part of t, computed exactly up to the
    cap B_max: residual > 1 after removing primes <= B_max means a
    prime-power part > B_max, recorded as a sentinel > B_max.
    The window [n+1, n+g+k] has length B+1, so counts depend only
    on B; they are then mapped back to (k, g) pairs.
    """
    t0 = time.time()
    b_max = gap_max + max(ks) - 1
    t_limit = n_max + gap_max + max(ks)  # largest site ever inspected
    residual = np.arange(t_limit + 1, dtype=np.int64)
    residual[0] = 1
    q_max_part = np.ones(t_limit + 1, dtype=np.int64)
    for p in _primes_upto(b_max):
        cnt = np.zeros(t_limit + 1, dtype=np.int64)
        while True:
            divisible = residual % p == 0
            # residual == 1 is never divisible; t = 0 was reset to 1.
            if not divisible.any():
                break
            residual[divisible] //= p
            cnt[divisible] += 1
        if cnt.any():
            q_max_part = np.maximum(q_max_part, np.power(p, cnt))
    sentinel = b_max + 1
    q_max_part[residual > 1] = sentinel
    del residual

    by_b: dict[int, dict] = {}
    b_values = sorted({g + k - 1 for k in ks for g in range(k, gap_max + 1)})
    for b in b_values:
        rough = q_max_part > b
        prefix = np.concatenate(([0], np.cumsum(rough, dtype=np.int64)))
        length = b + 1  # window [n+1, n+B+1] inclusive
        window_rough = prefix[length + 1 : length + 1 + n_max] - prefix[1 : 1 + n_max]
        survivors = np.flatnonzero(window_rough == 0)
        by_b[b] = {
            "bound_B": b,
            "window_length": length,
            "survivor_starts": int(survivors.size),
            "largest_survivor_start": int(survivors[-1]) if survivors.size else None,
            "smallest_survivor_start": int(survivors[0]) if survivors.size else None,
        }

    per_k = {}
    for k in ks:
        rows = []
        for g in range(k, gap_max + 1):
            b = g + k - 1
            rows.append({"gap": g, **by_b[b]})
        per_k[str(k)] = {
            "gap_range": [k, gap_max],
            "total_survivor_start_gap_pairs": sum(
                r["survivor_starts"] for r in rows
            ),
            "rows": rows,
        }
    return {
        "starts_range": [0, n_max - 1],
        "gap_max": gap_max,
        "condition": "Q(t) <= B=g+k-1 for all t in [n+1, n+g+k]",
        "per_k": per_k,
        "seconds": round(time.time() - t0, 3),
    }


# ----------------------------------------------------------------------
# Report writing
# ----------------------------------------------------------------------

def write_markdown(path: Path, payload: dict) -> None:
    ks = payload["parameters"]["ks"]
    n_max = payload["parameters"]["n_max"]
    results = payload["search"]
    total_hits = sum(r["disjoint_equal_pairs"] for r in results)
    lines: list[str] = []
    add = lines.append

    add("# Erdős #677 piece B — exact checker + disjoint-collision search")
    add("")
    add("`M_k(n) = lcm(n+1, ..., n+k)`. A disjoint collision is same length "
        "`k`, starts `n < m`, gap `g = m - n >= k` (disjoint intervals), "
        "`M_k(n) = M_k(m)`. Certificate format: "
        '`{"length": k, "start": n, "gap": g}` with `m = n + g`.')
    add("")
    add("## Verdict")
    add("")
    if total_hits == 0:
        add(f"**No disjoint collision with both starts in `[0, {n_max:,})` "
            f"for any `k` in {ks}.** This is an exact bounded-search "
            "result only: it says nothing about starts "
            f"`>= {n_max:,}`, and a timeout/bound is neither a proof of "
            "nonexistence in general nor evidence about the unbounded "
            "question.")
    else:
        add(f"**{total_hits} disjoint collision(s) found** — see table; "
            "each was exact-verified with `checker.check_pair`.")
    add("")
    add("## Search bounds (exact)")
    add("")
    add("| k | starts searched | exact-equal pairs | overlapping-equal pairs "
        "| disjoint-equal pairs | fingerprint-only groups | seconds |")
    add("|---:|---:|---:|---:|---:|---:|---:|")
    for r in results:
        add(f"| {r['length']} | 0..{r['start_range'][1]:,} "
            f"({r['starts_searched']:,}) | {r['exact_equal_pairs']} "
            f"| {r['overlapping_equal_pairs']} "
            f"| {r['disjoint_equal_pairs']} "
            f"| {r['fingerprint_only_groups']} | {r['seconds_total']} |")
    add("")
    add("Method: for each start, exact `M_k(n)` via `math.lcm`, store "
        "fingerprint `M_k(n) mod (2^61-1)` (uint64 array), sort, and "
        "recompute exact LCMs for every multi-start fingerprint group. "
        "Equal LCMs have equal fingerprints, so no equal pair among "
        "searched starts can be missed; fingerprint collisions are "
        "discarded by exact recomputation, and any disjoint hit is "
        "cross-checked by `checker.check_pair` (direct, bulk-gcd, "
        "site-gcd both directions, and prime-power routes must agree).")
    add("")
    add("All exact-equal groups found (all overlapping, i.e. gap < k, "
        "unless listed as disjoint hits):")
    add("")
    for r in results:
        groups = r["exact_equal_groups"]
        desc = "; ".join(
            f"starts {g['starts']} (M={g['lcm']})" for g in groups
        ) or "none"
        add(f"- k={r['length']}: {desc}")
        for hit in r["disjoint_hits"]:
            add(f"  - DISJOINT HIT certificate {hit['certificate']}, "
                f"M={hit['lcm']}, verdict {hit['verdict']}")
    add("")
    add("## Checker controls (all must reject as disjoint collisions)")
    add("")
    c = payload["controls"]
    r = c["overlapping_equal_rejected"]
    add(f"1. Overlapping equal-LCM rejected: k=7, n=2, m=3, "
        f"M={r['lcm_start']} both, gap 1 < 7 → `{r['verdict']}`.")
    r = c["one_way_divisibility_rejected"]
    fm = r["first_missing_reverse"]
    add(f"2. One-way divisibility rejected as equality: k=7, n=0, m=7 "
        f"(disjoint, gap 7), M_7(0)={r['lcm_start']} divides "
        f"M_7(7)={r['lcm_start2']}, not conversely → `{r['verdict']}`. "
        f"First missing prime power in the reverse direction "
        f"(smallest prime): p={fm['prime']}, q={fm['q_source']} "
        f"(owner {fm['owners_source']}) vs target exponent "
        f"{fm['exponent_target']} (q={fm['q_target']}, "
        f"owner {fm['owners_target']}); full missing list in JSON.")
    r = c["split_owner"]
    add(f"3. Split-owner: k=7, n=3, m=11, M_7(3)={r['lcm_start']} divides "
        f"M_7(11)={r['lcm_start2']}. Site x={r['split_owner_site']} has "
        "no multiple among sites 12..18, yet x divides M_7(11): its "
        "prime-power parts are owned by different sites "
        f"{r['split_owner_prime_power_owners']}. Site-gcd route "
        "(`gcd(x, B) == x` for all sites x) handles this; a "
        "single-owner-per-site check would not.")
    r = c["unequal_length_equality_rejected"]
    add(f"4. Unequal-length equality rejected: M_7(0)={r['lcm_start']} = "
        f"M_2(19)=lcm(20,21), disjoint but lengths 7 != 2 → "
        f"`{r['verdict']}`.")
    add("")
    add("Bidirectional gcd equivalence is asserted inside "
        "`checker.check_pair` on every call: direct divisibility, "
        "`A // gcd(A,B) == 1`, site-wise `gcd(x,B) == x`, and the "
        "prime-power (missing maximal prime power) route, in both "
        "directions. `first_missing_*` is the missing maximal prime "
        "power with smallest prime; the full sorted list is returned.")
    add("")
    add("## Gap-band candidate filtering (site divisor constraints)")
    add("")
    add("If `M_k(n) = M_k(n+g)`, `g >= k`, each maximal prime power `q` "
        "of either interval divides its owner site and a site of the "
        "other interval, so `q` divides a difference in "
        "`{g-k+1, ..., g+k-1}` and `q <= B := g+k-1`. Hence every site "
        "`t` in the union window `[n+1, n+g+k]` (length `B+1`) satisfies "
        "`Q(t) <= B`, where `Q(t)` is the largest prime-power part of "
        "`t` — in particular neither interval contains a prime `> B`. "
        "Exact survivor counts for this necessary condition "
        f"(starts `0..{payload['gap_band']['starts_range'][1]:,}`, "
        f"gaps `k..{payload['gap_band']['gap_max']}`):")
    add("")
    add("| k | gap range | survivor (start, gap) pairs | survivors at "
        "smallest gap | largest survivor start (any gap in range) |")
    add("|---:|---:|---:|---:|---:|")
    for k in ks:
        pk = payload["gap_band"]["per_k"][str(k)]
        first = pk["rows"][0]
        largest = max(
            (r["largest_survivor_start"] for r in pk["rows"]
             if r["largest_survivor_start"] is not None),
            default=None,
        )
        add(f"| {k} | {pk['gap_range'][0]}..{pk['gap_range'][1]} "
            f"| {pk['total_survivor_start_gap_pairs']} "
            f"| {first['survivor_starts']} "
            f"| {largest} |")
    add("")
    add("Survivors are candidates passing a necessary condition only "
        "(bound part; the full per-pair filter in "
        "`checker.site_divisor_constraints` also requires each maximal "
        "`q` to divide some band difference). Passing is not equality: "
        "e.g. (k=7, n=0, g=7) passes the filter but is one-way "
        "divisibility, not a collision; (k=7, n=100, g=7) is rejected "
        "by the filter (maximal prime powers 107 and 113 exceed "
        "B=13). Full per-(k,gap) counts are in `search-results.json`.")
    add("")
    add("## Reproduce")
    add("")
    add("```")
    add(payload["parameters"]["command"])
    add("python3 checker.py controls")
    add("python3 checker.py certificate 7 2 1   # overlapping control")
    add("python3 checker.py check 7 0 19 --k2 2 # unequal-length control")
    add("```")
    add("")
    add(f"Environment: Python {payload['environment']['python']}, "
        f"NumPy {payload['environment']['numpy']}, "
        f"{payload['environment']['platform']}. "
        f"Wall time {payload['wall_seconds']}s. No PR opened.")
    add("")
    path.write_text("\n".join(lines), encoding="utf-8")


# ----------------------------------------------------------------------
# Main
# ----------------------------------------------------------------------

def main() -> None:
    ap = argparse.ArgumentParser(description="Disjoint interval-LCM collision search")
    ap.add_argument("--n-max", type=int, default=10_000_000,
                    help="search starts 0 <= n < n_max (default 10^7)")
    ap.add_argument("--ks", type=int, nargs="+", default=list(range(7, 13)))
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--gap-band-n", type=int, default=2_000_000)
    ap.add_argument("--gap-max", type=int, default=64)
    ap.add_argument("--out-json", default="search-results.json")
    ap.add_argument("--out-md", default="search-results.md")
    args = ap.parse_args()

    t0 = time.time()
    tasks = [(k, args.n_max) for k in args.ks]
    if args.workers > 1:
        with mp.get_context("fork").Pool(args.workers) as pool:
            results = pool.map(search_k, tasks)
    else:
        results = [search_k(t) for t in tasks]
    for r in results:
        print(f"k={r['length']} starts< {args.n_max}: "
              f"equal_pairs={r['exact_equal_pairs']} "
              f"disjoint={r['disjoint_equal_pairs']} "
              f"({r['seconds_total']}s)", flush=True)

    gap_band = gap_band_stats(args.gap_band_n, args.ks, args.gap_max)
    print(f"gap-band stats done ({gap_band['seconds']}s)", flush=True)

    payload = {
        "parameters": {
            "ks": args.ks,
            "n_max": args.n_max,
            "start_range": [0, args.n_max - 1],
            "fingerprint_modulus": str(FINGERPRINT_MODULUS),
            "workers": args.workers,
            "command": "python3 search.py " + " ".join(sys.argv[1:]),
        },
        "search": results,
        "gap_band": gap_band,
        "controls": checker.controls(),
        "environment": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "platform": platform.platform(),
        },
        "wall_seconds": round(time.time() - t0, 3),
    }
    Path(args.out_json).write_text(json.dumps(payload, indent=2), encoding="utf-8")
    write_markdown(Path(args.out_md), payload)
    print(f"wrote {args.out_json} and {args.out_md} "
          f"in {payload['wall_seconds']}s")


if __name__ == "__main__":
    main()

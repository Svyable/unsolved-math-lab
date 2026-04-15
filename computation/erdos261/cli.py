#!/usr/bin/env python3
"""
Command-line interface for the Erdős 261 research engine.

Usage examples:

    # Verify the Borwein-Loring family for M=3..9
    python -m erdos261.cli borwein-loring 3 9

    # Run the greedy algorithm for n=1..200 and write results
    python -m erdos261.cli survey 200

    # Find all representations of a specific n with at most k terms
    python -m erdos261.cli search 7 --max-k 10

    # Verify a specific representation
    python -m erdos261.cli verify 4 5 6
"""

import argparse
import json
import sys
import time

from . import engine


def cmd_borwein_loring(args: argparse.Namespace) -> None:
    """Verify the Borwein-Loring infinite family for M in [lo, hi]."""
    print(f"Borwein-Loring family verification for M = {args.lo}..{args.hi}")
    print("-" * 60)
    all_ok = True
    for M in range(args.lo, args.hi + 1):
        n, seq = engine.borwein_loring_family(M)
        ok = engine.verify_representation(n, seq)
        status = "OK" if ok else "FAIL"
        print(f"  M={M:>3d}  n={n:>8d}  k={len(seq):>3d}  a_k={seq[-1]:>10d}  [{status}]")
        if not ok:
            all_ok = False
    print("-" * 60)
    print("All verified." if all_ok else "SOME FAILURES — check above.")


def cmd_survey(args: argparse.Namespace) -> None:
    """Run greedy search for n=1..n_max and write a JSON summary."""
    n_max = args.n_max
    print(f"Greedy survey for n = 1..{n_max}")
    t0 = time.time()
    results = engine.survey(n_max, verbose=args.verbose)
    elapsed = time.time() - t0

    total = n_max
    found = len(results)
    failed = [n for n in range(1, n_max + 1) if n not in results]

    summary = {
        "description": f"Greedy algorithm survey for Erdős 261, n=1..{n_max}",
        "total_n": total,
        "solutions_found": found,
        "failed_n": failed,
        "elapsed_seconds": round(elapsed, 3),
        "max_k": max((len(v) for v in results.values()), default=0),
        "sample_representations": {},
    }

    # Include a few sample representations
    samples = sorted(results.keys())[:20]
    for n in samples:
        summary["sample_representations"][str(n)] = {
            "k": len(results[n]),
            "sequence": results[n],
            "a_max": results[n][-1],
        }

    out_path = args.output
    with open(out_path, "w") as f:
        json.dump(summary, f, indent=2)

    print(f"  Solved: {found}/{total}")
    if failed:
        print(f"  Failed: {failed[:20]}{'...' if len(failed) > 20 else ''}")
    else:
        print("  All n solved by greedy algorithm.")
    print(f"  Elapsed: {elapsed:.2f}s")
    print(f"  Results written to {out_path}")


def cmd_search(args: argparse.Namespace) -> None:
    """Exhaustive search for all representations of n with k <= max_k terms."""
    n = args.n
    max_k = args.max_k
    print(f"Exhaustive search for n={n}, max_k={max_k}")
    t0 = time.time()
    solutions = engine.search_all_representations(n, max_k=max_k)
    elapsed = time.time() - t0

    if not solutions:
        print(f"  No representations found with k <= {max_k}.")
    else:
        print(f"  Found {len(solutions)} representation(s):")
        for i, seq in enumerate(solutions, 1):
            ok = engine.verify_representation(n, seq)
            status = "verified" if ok else "ERROR"
            print(f"    {i}. k={len(seq)}  seq={seq}  [{status}]")
    print(f"  Elapsed: {elapsed:.2f}s")


def cmd_verify(args: argparse.Namespace) -> None:
    """Verify a specific representation n / 2^n = sum a_i / 2^{a_i}."""
    n = args.n
    seq = args.a
    ok = engine.verify_representation(n, seq)
    lhs = engine.target(n)
    rhs = sum(engine.term(a) for a in seq)
    print(f"n={n}  seq={seq}")
    print(f"  LHS = n/2^n = {lhs}")
    print(f"  RHS = sum   = {rhs}")
    print(f"  Match: {ok}")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Erdős Problem 261: computational research engine"
    )
    sub = parser.add_subparsers(dest="command", required=True)

    # borwein-loring
    p_bl = sub.add_parser(
        "borwein-loring",
        help="Verify the Borwein-Loring infinite family",
    )
    p_bl.add_argument("lo", type=int, help="Starting M (>= 3)")
    p_bl.add_argument("hi", type=int, help="Ending M")
    p_bl.set_defaults(func=cmd_borwein_loring)

    # survey
    p_sv = sub.add_parser(
        "survey",
        help="Run greedy algorithm for n=1..N",
    )
    p_sv.add_argument("n_max", type=int, help="Upper bound on n")
    p_sv.add_argument("-o", "--output", default="survey_results.json", help="Output JSON path")
    p_sv.add_argument("-v", "--verbose", action="store_true")
    p_sv.set_defaults(func=cmd_survey)

    # search
    p_se = sub.add_parser(
        "search",
        help="Exhaustive search for all representations of n",
    )
    p_se.add_argument("n", type=int, help="The integer n")
    p_se.add_argument("--max-k", type=int, default=10, help="Max terms")
    p_se.set_defaults(func=cmd_search)

    # verify
    p_ve = sub.add_parser(
        "verify",
        help="Verify a specific representation",
    )
    p_ve.add_argument("n", type=int, help="The integer n")
    p_ve.add_argument("a", type=int, nargs="+", help="The sequence a_1 ... a_k")
    p_ve.set_defaults(func=cmd_verify)

    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()

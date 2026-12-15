#!/usr/bin/env python3
"""Fail-closed source and named axiom-receipt audit for the Erdos 708 module."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

EXPECTED = (
    "Erdos708.prod_dvd_of_bundled_repairs",
    "Erdos708.rank_three_deduplication_falsifier",
    "Erdos708.own_anchor_falsifier",
    "Erdos708.exists_other_multiple",
    "Erdos708.exists_interval_cover_bundled",
    "Erdos708.repeated_repair_example",
)
ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})
MATHLIB_SHA = "0df444a360eaa60ab8c11dca51a86af692955474"
FORBIDDEN_SOURCE = re.compile(
    r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|ofReduceBool|ofReduceNat)\b"
    r"|#eval\b|#extern\b|run_tac\b"
)
RECEIPT = re.compile(
    r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]"
    r"|does not depend on any axioms)"
)


def check_source(source: str) -> None:
    bad = FORBIDDEN_SOURCE.search(source)
    if bad:
        raise ValueError(f"forbidden source escape: {bad.group(0)}")
    prints = re.findall(r"(?m)^\s*#print axioms\s+([A-Za-z0-9_.]+)\s*$", source)
    if tuple(prints) != EXPECTED:
        raise ValueError(f"expected exactly the ordered six public axiom prints, got {prints!r}")


def check_log(log: str) -> dict[str, list[str]]:
    receipts: dict[str, list[str]] = {}
    for match in RECEIPT.finditer(log):
        name, raw = match.groups()
        if name in receipts:
            raise ValueError(f"duplicate receipt: {name}")
        axioms = [] if raw is None or not raw.strip() else [
            a.strip() for a in raw.split(",")
        ]
        unknown = set(axioms) - ALLOWED
        if unknown:
            raise ValueError(f"unaccepted axioms for {name}: {sorted(unknown)}")
        receipts[name] = axioms
    if set(receipts) != set(EXPECTED):
        raise ValueError(f"receipt names differ: {sorted(receipts)}")
    if re.search(r"(?m)^.*\b(?:error|warning):", log):
        raise ValueError("compiler log contains an error or warning")
    return receipts


def self_test() -> None:
    source = "\n".join("#print axioms " + n for n in EXPECTED)
    good = "\n".join("'" + n + "' depends on axioms: [propext]" for n in EXPECTED)
    check_source(source)
    check_log(good)
    check_log(good.replace("[propext]", "[]"))
    check_log("\n".join("'" + n + "' does not depend on any axioms" for n in EXPECTED))
    cases = [
        (check_log, good.replace("[propext]", "[propext, sorryAx]", 1)),
        (check_log, good.replace("[propext]", "[External.unproved]", 1)),
        (check_log, "\n".join(good.splitlines()[:-1])),
        (check_log, good + "\n" + good.splitlines()[0]),
        (check_log, good + "\nCollisionCover.lean:1:1: warning: unexpected"),
        (check_source, source + "\nexample : False := by sorry"),
        (check_source, source + "\naxiom bad : False"),
        (check_source, source + "\nexample : True := by native_decide"),
        (check_source, source + "\n#print axioms Extra.name"),
    ]
    for fn, bad in cases:
        try:
            fn(bad)
        except ValueError:
            continue
        raise AssertionError(f"gate accepted a negative test: {bad}")
    print(f"AUDIT SELF-TEST PASS: 4 positive and {len(cases)} rejection cases")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--check-source", action="store_true")
    parser.add_argument("--source", type=Path, default=Path(__file__).with_name("CollisionCover.lean"))
    parser.add_argument("--log", type=Path)
    parser.add_argument("--manifest", type=Path)
    parser.add_argument("--commit")
    parser.add_argument("--mathlib-repo", type=Path)
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return 0
    source_bytes = args.source.read_bytes()
    check_source(source_bytes.decode("utf-8"))
    if args.check_source:
        print("SOURCE ESCAPE GUARD PASS")
        return 0
    if args.log is None or args.manifest is None or args.mathlib_repo is None:
        parser.error("receipt audit needs --log, --manifest, and --mathlib-repo")
    commit = args.commit or subprocess.check_output(
        ["git", "rev-parse", "HEAD"], text=True
    ).strip()
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise ValueError("expected a complete Git commit SHA")
    mathlib_sha = subprocess.check_output(
        ["git", "-C", str(args.mathlib_repo), "rev-parse", "HEAD"], text=True
    ).strip()
    if mathlib_sha != MATHLIB_SHA:
        raise ValueError(f"mathlib pin mismatch: {mathlib_sha}")
    log_bytes = args.log.read_bytes()
    receipts = check_log(log_bytes.decode("utf-8"))
    manifest = {
        "source_commit": commit,
        "source_file": "research/erdos708-collision-repair/CollisionCover.lean",
        "source_sha256": hashlib.sha256(source_bytes).hexdigest(),
        "log_sha256": hashlib.sha256(log_bytes).hexdigest(),
        "lean_toolchain": "leanprover/lean4:v4.33.1",
        "mathlib_commit": mathlib_sha,
        "allowed_axioms": sorted(ALLOWED),
        "receipts": receipts,
    }
    args.manifest.write_text(json.dumps(manifest, indent=2) + "\n")
    print("SIX NAMED AXIOM RECEIPTS PASS")
    print(json.dumps(manifest, indent=2))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, AssertionError) as exc:
        print(f"AUDIT FAILED: {exc}", file=sys.stderr)
        sys.exit(1)

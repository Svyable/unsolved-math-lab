#!/usr/bin/env python3
"""Reject missing or nonstandard theorem axioms at the exact compiled head."""
import pathlib
import re
import sys

def verify(path: str) -> None:
    data = pathlib.Path(path).read_text()
    expected = {
        "Erdos278K3b." + x for x in (
            "pairs_at_baseline_iff_no_triples",
            "numerator_eq_bound_iff_no_triples",
            "pinnedMiddle_no_triples",
            "pinnedMiddle_not_constant",
            "pinnedMiddle_attains_bound",
            "strictness_boundary_falsifier",
        )
    }
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in sorted(expected):
        pattern = rf"'{re.escape(name)}' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        found = list(re.finditer(pattern, data))
        if len(found) != 1:
            raise SystemExit(f"{name}: expected one axiom report, got {len(found)}")
        deps = {x.strip() for x in (found[0].group(1) or "").split(",") if x.strip()}
        if not deps <= allowed:
            raise SystemExit(f"{name}: nonstandard axioms {deps - allowed}")
    print(f"PASS: {len(expected)} exact Lean reports, standard axioms only")

if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: audit_rigidity.py FILE")
    verify(sys.argv[1])

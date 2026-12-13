#!/usr/bin/env python3
"""Reject missing or nonstandard theorem axioms at the exact compiled head."""
import pathlib
import re
import sys

def verify(path: str) -> None:
    data = pathlib.Path(path).read_text()
    rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", data)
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
    actual = [name for name, _ in rows]
    if len(actual) != len(expected) or set(actual) != expected:
        raise SystemExit(f"missing/duplicate axiom reports: expected {expected}, got {actual}")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, quoted in rows:
        deps = set(filter(None, quoted.split(", ")))
        if not deps <= allowed:
            raise SystemExit(f"{name}: nonstandard axioms {deps - allowed}")
    print(f"PASS: {len(rows)} exact Lean reports, standard axioms only")

if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: audit_rigidity.py FILE")
    verify(sys.argv[1])

#!/usr/bin/env python3
"""Formalization-farm gate: candidate JSON -> click-ready / parked-with-reason.

Encodes stages 1+5+6 of research/formalization-farm/README.md.
Explicit raises only (survives python3 -O). No bare assert.
Usage: farm_gate.py candidates.json   |   farm_gate.py --self-test
"""
import json
import sys

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check(cond, msg):
    if not cond:
        raise ValueError(msg)


def evaluate(c):
    """Return (verdict, reasons). verdict in {click-ready, parked, rejected}."""
    reasons = []
    # Stage 1: target selection (hard rejects: cooking these wastes a burner)
    if c.get("palomar_dup"):
        return "rejected", ["palomar dup: exact statement already registered"]
    if c.get("formal_proof"):
        return "rejected", ["fc already has formal_proof link"]
    if c.get("fc_status") not in ("research solved", "solved variant"):
        return "rejected", [f"fc_status={c.get('fc_status')!r} not research-solved"]
    if not c.get("fc_sorry"):
        return "rejected", ["fc statement is not sorry (already proved upstream)"]
    # Parked: real target, not yet click-ready
    if c.get("deep_input_unformalized"):
        reasons.append(f"deep input unformalized: {c['deep_input_unformalized']}")
    if not c.get("statement_pinned"):
        reasons.append("statement not byte-pinned to upstream commit")
    if not c.get("lean_exit0"):
        reasons.append("Lean build not exit 0 at exact head")
    if c.get("sorry_count", 1) != 0:
        reasons.append(f"sorry_count={c.get('sorry_count')} != 0")
    axioms = set(c.get("axioms", []))
    if not axioms <= STANDARD_AXIOMS:
        reasons.append(f"non-standard axioms: {sorted(axioms - STANDARD_AXIOMS)}")
    if not c.get("checker_controls"):
        reasons.append("checker controls (positive/falsifier/boundary) not passing")
    if not c.get("ci_exact_head_green"):
        reasons.append("exact-head CI not green")
    if not (c.get("comparator") and c.get("formalization_yaml")):
        reasons.append("packaging incomplete: comparator/yaml missing")
    if c.get("label") not in ("PURE", "classical formalization"):
        reasons.append(f"label={c.get('label')!r} not submission-exact")
    return ("parked", reasons) if reasons else ("click-ready", [])


def rank(candidates):
    """Leverage rank: Mathlib-close and short classical proof first."""
    return sorted(candidates,
                  key=lambda c: (c.get("proof_pages", 99), -c.get("mathlib_proximity", 0)))


def run(candidates):
    out = {"click-ready": [], "parked": [], "rejected": []}
    for c in rank(candidates):
        verdict, reasons = evaluate(c)
        out[verdict].append({"id": c["id"], "reasons": reasons})
    return out


GOOD = dict(id="erdos-675-squarefree", fc_status="solved variant", fc_sorry=True,
            formal_proof=None, palomar_dup=False, statement_pinned=True,
            lean_exit0=True, sorry_count=0, axioms=["propext", "Quot.sound"],
            checker_controls=True, ci_exact_head_green=True, comparator=True,
            formalization_yaml=True, label="classical formalization",
            proof_pages=2, mathlib_proximity=8)


def self_test():
    # Positive control: fully gated row is click-ready.
    v, r = evaluate(dict(GOOD))
    check(v == "click-ready" and r == [], f"positive control failed: {v} {r}")
    # Falsifier controls: smallest mutations that MUST be rejected/parked.
    for mut, want in [
        ({"palomar_dup": True}, "rejected"),          # dup blocks, however green
        ({"formal_proof": "PALOMAR-x"}, "rejected"),
        ({"fc_status": "research open"}, "rejected"),  # novel-or-gtfo lane, not farm
        ({"fc_sorry": False}, "rejected"),
        ({"sorry_count": 1}, "parked"),               # one sorry parks it
        ({"axioms": ["propext", "sorryAx"]}, "parked"),
        ({"ci_exact_head_green": False}, "parked"),   # green on old head != green
        ({"label": "conditional"}, "parked"),         # conditional != submission
        ({"deep_input_unformalized": "Green-Tao"}, "parked"),
    ]:
        v, _ = evaluate({**GOOD, **mut})
        check(v == want, f"falsifier {mut}: got {v}, want {want}")
    # Boundary controls: empty axiom set ok; exactly-standard set ok;
    # empty candidate list yields empty buckets (no phantom rows).
    check(evaluate({**GOOD, "axioms": []})[0] == "click-ready", "empty axioms")
    check(evaluate({**GOOD, "axioms": sorted(STANDARD_AXIOMS)})[0] == "click-ready",
          "full standard axiom set")
    check(run([]) == {"click-ready": [], "parked": [], "rejected": []}, "empty input")
    # Count conservation: bookkeeping never inflates rows.
    rows = [dict(GOOD), {**GOOD, "id": "x", "palomar_dup": True},
            {**GOOD, "id": "y", "sorry_count": 2}]
    out = run(rows)
    check(sum(len(v) for v in out.values()) == 3, "row count not conserved")
    print("farm_gate self-test PASS (positive/falsifier/boundary)")


if __name__ == "__main__":
    if len(sys.argv) == 2 and sys.argv[1] == "--self-test":
        self_test()
    elif len(sys.argv) == 2:
        with open(sys.argv[1]) as f:
            print(json.dumps(run(json.load(f)), indent=2))
    else:
        raise SystemExit(__doc__)

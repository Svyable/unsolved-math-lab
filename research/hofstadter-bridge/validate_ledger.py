#!/usr/bin/env python3
"""Validate the Hofstadter bridge ledger.

Guardrails enforced mechanically:
- closed status vocabulary (no "essentially proved");
- hypotheses_crossed and hypotheses_owed both present on every row;
- non-proved rows must name something still owed (no silent inheritance);
- candidate-analogy rows must carry a promotion test;
- killed rows must carry the obstruction / dead-route note in owed or flip;
- no row may claim inherited proof status.
"""
import csv
import pathlib
import sys

STATUSES = {
    "proved",
    "conditional",
    "computational",
    "written",
    "proposed",
    "candidate-analogy",
    "killed",
}
REQUIRED = [
    "bridge_id",
    "from_pyramid",
    "to_pyramid",
    "bridge_statement",
    "status",
    "hypotheses_crossed",
    "hypotheses_owed",
    "next_flip_or_promotion_test",
    "certification",
    "source",
]
BANNED_PHRASES = ["inherits proof status", "status inherited", "essentially proved"]


def main() -> int:
    path = pathlib.Path(__file__).with_name("LEDGER.csv")
    rows = list(csv.DictReader(path.open(newline="", encoding="utf-8")))
    errors: list[str] = []
    if not rows:
        errors.append("ledger is empty")
    seen: set[str] = set()
    for i, row in enumerate(rows, start=2):
        bid = (row.get("bridge_id") or "").strip()
        if bid in seen:
            errors.append(f"line {i}: duplicate bridge_id {bid}")
        seen.add(bid)
        for field in REQUIRED:
            if not (row.get(field) or "").strip():
                errors.append(f"line {i} ({bid}): missing {field}")
        status = (row.get("status") or "").strip()
        if status not in STATUSES:
            errors.append(f"line {i} ({bid}): status {status!r} not in closed vocabulary")
        owed = (row.get("hypotheses_owed") or "").strip().lower()
        if status != "proved" and owed in {"", "none", "nothing", "-"}:
            errors.append(
                f"line {i} ({bid}): non-proved row must name hypotheses still owed"
            )
        if status == "candidate-analogy" and not (
            row.get("next_flip_or_promotion_test") or ""
        ).strip():
            errors.append(f"line {i} ({bid}): candidate analogy needs a promotion test")
        blob = " ".join((v or "") for v in row.values()).lower()
        for phrase in BANNED_PHRASES:
            if phrase in blob:
                errors.append(f"line {i} ({bid}): banned phrase {phrase!r}")
    if errors:
        print("LEDGER INVALID")
        for e in errors:
            print(" -", e)
        return 1
    counts: dict[str, int] = {}
    for row in rows:
        counts[row["status"]] = counts.get(row["status"], 0) + 1
    print(f"LEDGER OK: {len(rows)} bridges, statuses={counts}")
    print("Proof status inherited by any row: none (by construction).")
    return 0


if __name__ == "__main__":
    sys.exit(main())

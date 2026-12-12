#!/usr/bin/env python3
"""Validate matrix.csv: closed status vocabulary, leverage range, no empty cells."""
import csv, pathlib, sys

path = pathlib.Path(__file__).with_name("matrix.csv")
rows = list(csv.DictReader(path.open()))
assert rows, "empty matrix"
cols = ["field", "spicy_statement", "status", "lean_readiness", "leverage",
        "falsifier", "upstairs_primary", "upstairs_secondary", "note"]
coords = {"symmetry", "curvature", "budget", "reflection", "spectrum/budget", "scale/budget"}
fields = set()
for r in rows:
    for c in cols:
        assert r[c].strip(), f"empty {c} in {r['field']}"
    assert r["field"] not in fields, f"duplicate field {r['field']}"
    fields.add(r["field"])
    assert any(k in r["status"] for k in ("OPEN", "VERIFIED", "CLAIM")), r["field"]
    assert 1 <= int(r["leverage"]) <= 5, r["field"]
    assert r["upstairs_primary"] in coords, (r["field"], r["upstairs_primary"])
    # model theorems must not silently claim the world
    if "VERIFIED" in r["status"] and "model" in r["status"].lower():
        assert "CLAIM" in r["status"] or "model" in r["falsifier"].lower(), r["field"]
print(f"MATRIX OK: {len(rows)} fields, "
      f"{sum('OPEN' in r['status'] for r in rows)} open, "
      f"{sum('VERIFIED' in r['status'] for r in rows)} verified-in-scope, "
      f"{sum('CLAIM' in r['status'] for r in rows)} with claim component")

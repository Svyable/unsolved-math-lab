#!/usr/bin/env python3
"""Daily chat/contribution matrix validator. A 4.2 claim must be earned by rows."""
import csv, sys, pathlib
W = {"I": .25, "D": .15, "F": .15, "N": .10, "R": .15, "L": .10, "A": .10}
assert abs(sum(W.values()) - 1) < 1e-9
path = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else "matrix.csv")
rows = list(csv.DictReader(path.open()))
assert rows, "empty matrix"
best = 0.0
for r in rows:
    for k in ("date","contribution","owner","status","evidence","residual","next_flip"):
        assert r[k].strip(), f"missing {k}: {r}"
    s = {k: float(r[k]) for k in W}
    assert all(0 <= v <= 5 for v in s.values()), r
    score = sum(W[k]*s[k] for k in W)
    if s["F"] >= 4 or s["R"] >= 4:
        assert any(t in r["evidence"] for t in ("exit0","CI green","merged","standard axioms","zero axioms")), \
            f"F/R>=4 needs build evidence: {r['contribution']}"
    if s["N"] >= 4:
        assert r["novel_mechanism"].strip() and "none" not in r["novel_mechanism"], \
            f"N>=4 needs named novel mechanism: {r['contribution']}"
    if score >= 4.2:
        assert min(s.values()) >= 3.5, f"4.2 row has dimension <3.5: {r['contribution']}"
    best = max(best, score)
    print(f"{score:.3f}  {r['contribution']}  ({r['owner']}, {r['status']})")
print(f"BEST {best:.3f}")
print("MATRIX OK: 4.2 earned" if best >= 4.2 else "MATRIX OK: no 4.2 row yet, say so plainly")

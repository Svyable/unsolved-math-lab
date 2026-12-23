#!/usr/bin/env bash
# Incidence ledger packet check: Lean exit 0, standard axioms, controls.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
if grep -nE '\b(sorry|admit|native_decide)\b' IncidenceLedger.lean; then
  echo "FAIL: forbidden admission/tactic found" >&2
  exit 1
fi
out="$(elan run leanprover/lean4:v4.36.0 lean -DwarningAsError=true IncidenceLedger.lean)"
echo "$out"
if echo "$out" | grep -q 'sorryAx'; then
  echo "FAIL: sorryAx in axiom audit" >&2
  exit 1
fi
# Every audited declaration: axioms subset of standard three.
python3 - "$out" <<'PY'
import re, sys
log = sys.argv[1]
reports = re.findall(r"depends on axioms: \[([^\]]*)\]|does not depend on any axioms", log)
if len(reports) != 7:
    raise SystemExit(f"FAIL: expected 7 axiom reports, got {len(reports)}")
for r in reports:
    axioms = {a.strip() for a in r.split(",") if a.strip()}
    if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"FAIL: nonstandard axioms {axioms}")
print("PASS: 7 declarations, standard axioms only")
PY
python3 check_ledger.py
python3 -O check_ledger.py

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -n "${ERDOS650_LEAN_BIN:-}" ]]; then
    L=("$ERDOS650_LEAN_BIN")
else
    L=(lake env lean)
fi
"${L[@]}" --version | grep -F 'version 4.35.0-rc2,'
git rev-parse HEAD
if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' MinimalDual.lean; then exit 1; fi
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
"${L[@]}" -DwarningAsError=true MinimalDual.lean | tee "$tmp"
python3 - "$tmp" <<'PY'
import re,sys
from pathlib import Path
text=Path(sys.argv[1]).read_text()
expected=set('minimal_exists card_exact dual_expansion circuit_iff_dual two_supports erase_preserves_neighbors crossing span_card bounded_track two_bounded_tracks matching_or_circuit real_matching_of_no_circuit onTrack_iff_actual trackTouches_eq circuit_iff_linear_cuts'.split())
rows=re.findall(r"^'Erdos650\.MinimalDual\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",text,re.M)
if len(rows)!=len(expected) or {x[0] for x in rows}!=expected:
    raise SystemExit(('audit names',rows))
for name,ax in rows:
    if {x.strip() for x in ax.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit((name,ax))
print('PASS fifteen named standard-only audits')
PY
python3 check.py
python3 -O check.py

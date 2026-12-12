#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
root="$(cd ../.. && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$root/research/erdos-650-minimal-dual"
if [[ -n "${ERDOS650_LEAN_BIN:-}" ]]; then
  L=("$ERDOS650_LEAN_BIN")
else
  L=(lake env lean)
fi
"${L[@]}" --version | grep -F 'version 4.35.0-rc2,'
git rev-parse HEAD
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
"${L[@]}" -DwarningAsError=true -o "$tmp/MinimalDual.olean" MinimalDual.lean > "$tmp/parent.log"
"${L[@]}" -DwarningAsError=true --root="$root" "$here/OverlapRatio.lean" | tee "$tmp/audit.log"
python3 - "$tmp/audit.log" <<'PY'
import re,sys
from pathlib import Path
expected=set('edge_ratio edge_lcm path_ratio path_factorial_ratio path_large_prime_power circuit_edge_ratio single_overlap_control component_divisor_lattice'.split())
rows=re.findall(r"^'Erdos650\.OverlapRatio\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",Path(sys.argv[1]).read_text(),re.M)
if len(rows)!=len(expected) or {x[0] for x in rows}!=expected:
    raise SystemExit(('audit names',rows))
for name,ax in rows:
    if {x.strip() for x in ax.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit((name,ax))
print('PASS eight named standard-only audits')
PY
cd "$here"
python3 check.py
python3 -O check.py

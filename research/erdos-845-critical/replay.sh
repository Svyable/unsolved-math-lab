#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$(tr -d '\n' < lean-toolchain)" = "leanprover/lean4:v4.33.1"
lean --version | tee lean-version.log
python3 - <<'PY'
from pathlib import Path
import re
for name in ("Critical", "Window", "Concentration", "Packing"):
    src=Path(name+".lean").read_text()
    # Source defense; the transitive axiom audit below is authoritative.
    src=re.sub(r"/-.*?-/", "", src, flags=re.S)
    src=re.sub(r"--[^\n]*", "", src)
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",src):
        raise SystemExit("untrusted proof construct in "+name)
PY
for name in Critical Window Concentration Packing; do
  lean -j1 -DwarningAsError=true -o "$name.olean" "$name.lean" | tee "$name.log"
done
python3 audit_axioms.py
python3 check.py
python3 -O check.py

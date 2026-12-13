#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
test "$(tr -d '\n' < lean-toolchain)" = "leanprover/lean4:v4.33.1"
lean --version | tee lean-version.log
python3 - <<'PY'
from pathlib import Path
from hashlib import sha256
from audit_axioms import EXPECTED
import re
if not Path("lean-version.log").read_text().startswith("Lean (version 4.33.1,"):
    raise SystemExit("unexpected Lean compiler version")
with Path("source-sha256.log").open("w") as log:
    for name in EXPECTED:
        path = Path(name + ".lean")
        raw = path.read_bytes()
        log.write(sha256(raw).hexdigest() + "  " + str(path) + "\n")
        src = re.sub(r"/-.*?-/", "", raw.decode(), flags=re.S)
        src = re.sub(r"--[^\n]*", "", src)
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", src):
            raise SystemExit("untrusted proof construct in " + name)
        # Prevent stale project objects from supplying imports.
        for suffix in (".olean", ".ilean", ".olean.private", ".olean.server"):
            Path(name + suffix).unlink(missing_ok=True)
PY
for name in Window Concentration Packing Bands CenterSequence Budget Critical WindowInjection ChoiceEnumeration WindowFamily WindowBand FiniteCount LocalResidues AdjacentSwap ActualSortedTail; do
  lean -j1 -DwarningAsError=true -o "$name.olean" "$name.lean" | tee "$name.log"
done
python3 audit_axioms.py | tee axioms.log
python3 check.py | tee check-normal.log
python3 -O check.py | tee check-optimized.log
cmp check-normal.log check-optimized.log

python3 local_controls.py | tee local-normal.log
python3 -O local_controls.py | tee local-optimized.log
cmp local-normal.log local-optimized.log

python3 swap_controls.py | tee swap-normal.log
python3 -O swap_controls.py | tee swap-optimized.log
cmp swap-normal.log swap-optimized.log

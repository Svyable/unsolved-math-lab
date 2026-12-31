#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
core_tmp=$(mktemp -d)
trap 'rm -rf "$core_tmp"' EXIT
if [[ -n "${CORE_GEOMETRY_LEAN_BIN:-}" ]]; then
  core_lean=("$CORE_GEOMETRY_LEAN_BIN")
else
  core_lean=(lean +leanprover/lean4:v4.36.0)
fi
"${core_lean[@]}" --version | tee "$core_tmp/version.log"
grep -q 'version 4.36.0,' "$core_tmp/version.log"
"${core_lean[@]}" -DwarningAsError=true -o "$core_tmp/CoreGeometry.olean" CoreGeometry.lean 2>&1 | tee core-build.log
python3 - <<'PY'
from pathlib import Path
import hashlib
import re
from audit import check, self_test
self_test()
data=Path("CoreGeometry.lean").read_bytes()
source=data.decode()
if re.findall(r"^import\s+(.+)$",source,re.M) != ["Init"]:
    raise ValueError("core proof must import only Init")
if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s+",source,re.M):
    raise ValueError("forbidden proof admission or custom axiom")
names=re.findall(r"#print axioms\s+([A-Za-z0-9_.]+)",source)
if len(names)!=8 or len(set(names))!=8:
    raise ValueError("expected eight distinct core exports")
count=check(Path("core-build.log").read_text(),names)
print("CORE_SOURCE_GIT_BLOB="+hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest())
print("CORE_SOURCE_SHA256="+hashlib.sha256(data).hexdigest())
print(f"PASS {count} exact core axiom reports; four negative audit controls rejected")
PY
echo CORE_GEOMETRY_EXIT=0

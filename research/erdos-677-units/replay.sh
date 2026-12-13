#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 units.py | tee "$work/a"
python3 -O units.py > "$work/b"
diff -u "$work/a" "$work/b"
if grep -En '\b(sorry|admit|axiom|native_decide)\b' Seven.lean; then exit 1; fi
lean --version | grep -F 'version 4.33.1'
lean -DwarningAsError=true Seven.lean | tee "$work/proof"
lean -DwarningAsError=true Seven.lean > "$work/replay"
diff -u "$work/proof" "$work/replay"
python3 - "$work/proof" <<'PY'
import sys,re
expected=set('universal carry correction period mod60 exact_equation rising residue_table minimum_period controls five'.split())
for line in open(sys.argv[1]):
    m=re.fullmatch(r"'Seven\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line.strip())
    if not m or m[1] not in expected:
        raise ValueError(line)
    expected.remove(m[1])
    if m[2] and set(m[2].split(', '))-{'propext','Classical.choice','Quot.sound'}:
        raise ValueError(line)
if expected:
    raise ValueError(expected)
PY

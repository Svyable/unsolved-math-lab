#!/usr/bin/env python3
"""Require an explicit standard-axiom result for every audited declaration."""
import re
from pathlib import Path
import sys

source = Path("Audit.lean").read_text()
names = re.findall(r"^#print axioms (\S+)$", source, re.M)
log = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
if not names or len(names) != len(set(names)):
    raise SystemExit("Missing or duplicate audited declarations")
for name in names:
    match = re.search(r"'" + re.escape(name) +
        r"' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", log)
    if match is None:
        raise SystemExit(f"Missing audit: {name}")
    axioms = {x.strip() for x in (match.group(2) or "").split(",") if x.strip()}
    if not axioms <= allowed:
        raise SystemExit(f"Nonstandard axioms for {name}: {sorted(axioms)}")
    print(f"PASS {name}: {sorted(axioms)}")
for path in Path(".").glob("*.lean"):
    text = path.read_text()
    if re.search(r"\b(sorry|admit|sorryAx|native_decide)\b|^\s*(?:unsafe\s+)?axiom\b", text, re.M):
        raise SystemExit(f"Forbidden proof escape in {path}")
print(f"PASS: {len(names)} named declarations audited")

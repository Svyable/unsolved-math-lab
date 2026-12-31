"""Check exact declaration coverage and the transitive kernel axiom allowlist."""
import collections
import json
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent
manifest = json.loads((root / "audit_manifest.json").read_text())
log = Path(sys.argv[1]).read_text()
reports = re.findall(
    r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    log, re.S,
)
counts = collections.Counter(name for name, _ in reports)
expected = set(manifest["declarations"])
if set(counts) != expected or any(n != 1 for n in counts.values()):
    raise SystemExit(f"axiom report mismatch: missing={expected-set(counts)}, unexpected={set(counts)-expected}, counts={counts}")
allowed = set(manifest["allowed_axioms"])
for name, raw in reports:
    axioms = {a.strip() for a in raw.split(",") if a.strip()}
    if not axioms <= allowed:
        raise SystemExit(f"unapproved axioms for {name}: {axioms-allowed}")
for module in manifest["modules"]:
    source = (root / (module + ".lean")).read_text()
    if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source):
        raise SystemExit(f"forbidden proof escape in {module}")
print(f"PASS: {len(expected)} exact declarations, standard axioms only")

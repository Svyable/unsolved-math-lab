"""Reject incomplete, duplicated or nonstandard transitive theorem audits."""
from pathlib import Path
import re
names = {
    "unique_deficiency", "saturated_impossible", "closure_falsifier",
    "pooled_count_falsifier", "capacity_boundary",
    "saturated_window_impossible", "integer_matching", "matching_of_card_le_ten",
    "fScale_three_small", "fScale_three_ten",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for file in ("TenCore.lean", "TenHall.lean"):
    if re.search(r"\b(sorry|admit|native_decide)\b", Path(file).read_text()):
        raise SystemExit("proof escape in " + file)
log = Path("core.log").read_text() + Path("hall.log").read_text()
rows = re.findall(
    r"^'Erdos650Ten\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
    log, re.M)
if len(rows) != len(names) or {name for name, _ in rows} != names:
    raise SystemExit("missing or duplicate axiom report: " + repr(rows))
for name, axioms in rows:
    if not {a.strip() for a in axioms.split(",") if a.strip()} <= allowed:
        raise SystemExit("nonstandard axiom in " + name)
print("PASS: all ten exact transitive axiom reports; no proof escapes")

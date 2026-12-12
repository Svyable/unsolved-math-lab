"""Compile a fresh copy and check named axiom reports, without proof escapes."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

SOURCE = Path(__file__).with_name("FourHall.lean")
EXPECTED = {
    "pair_sum_lower", "four_capacity_square", "four_capacity", "nineteen_occupancy_wall",
    "integer_matching_four", "full_matching_four", "hasMatching_four",
    "fScale_four_of_le_eighteen", "fScale_four_eighteen",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
source = SOURCE.read_text()
if re.search(r"\b(?:sorry|admit|native_decide|axiom)\b", source):
    raise SystemExit("proof escape in source")
if re.search(r"\b(?:unsafe|implemented_by|extern)\b", source):
    raise SystemExit("unexpected compiler escape")
outputs = []
for _ in range(2):
    with tempfile.TemporaryDirectory(prefix="erdos650-four-cut-") as directory:
        path = Path(directory) / "FourHall.lean"
        shutil.copyfile(SOURCE, path)
        result = subprocess.run(
            [os.environ.get("LEAN", "lean"), "-DwarningAsError=true", str(path)],
            cwd=directory, text=True, capture_output=True, check=False)
        print(result.stdout, end="")
        if result.stderr:
            print(result.stderr, file=sys.stderr, end="")
        if result.returncode:
            raise SystemExit(result.returncode)
        rows = re.findall(
            r"^'Erdos650\.WeightedMulticut\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
            result.stdout, re.M)
        if len(rows) != len(EXPECTED) or {name for name, _ in rows} != EXPECTED:
            raise SystemExit("missing or duplicate named axiom report")
        for name, text in rows:
            axioms = {item.strip() for item in text.split(",") if item.strip()}
            if not axioms <= ALLOWED:
                raise SystemExit(f"unexpected axioms in {name}: {axioms}")
        outputs.append(result.stdout)
if outputs[0] != outputs[1]:
    raise SystemExit("fresh replays disagree")
print("PASS two fresh Lean processes and nine standard-only named audits")

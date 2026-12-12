#!/usr/bin/env python3
"""Compile exact sources in a fresh directory and audit transitive axioms."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

EXPECTED = {
    "ProjectionBudget.lean": ("ErdosProjectionBudget", [
        "excess_five_clashes", "opposite_corners_moment",
        "four_by_four_capacity", "four_by_four_capacity_sharp"]),
    "FiberProjection.lean": ("Erdos1143.FiberProjection", [
        "fiber_projection_bound", "projection_deletion_bound",
        "column_defect_projection_bound", "column_defect_le_total",
        "total_defect_projection_bound", "relaxed_grid_falsifier"]),
    "ShadowIncidence.lean": ("Erdos644.ShadowIncidence", [
        "shadow_moment", "four_of_pair_cover", "p7_fourth_moment",
        "p7_incidence_bound", "seven_guard_needed", "sharp_stars_supported",
        "sharp_rank_two", "sharp_pair_cover", "coefficient_35_sharp"]),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
parser = argparse.ArgumentParser()
parser.add_argument("--mathlib", type=Path, required=True)
args = parser.parse_args()
source = Path(__file__).resolve().parent
mathlib = args.mathlib.resolve()
pin = subprocess.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True).strip()
if pin != "0df444a360eaa60ab8c11dca51a86af692955474":
    raise SystemExit("wrong Mathlib pin: " + pin)
version = subprocess.check_output(["lean", "--version"], text=True).strip()
if "version 4.33.1," not in version:
    raise SystemExit("wrong compiler: " + version)
print(version, flush=True)
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [
    mathlib / ".lake/build/lib/lean",
    *sorted((mathlib / ".lake/packages").glob("*/.lake/build/lib/lean"))])
failed = False
with tempfile.TemporaryDirectory(prefix="erdos-projection-audit-") as temp:
    temp = Path(temp)
    for file, (namespace, names) in EXPECTED.items():
        code = (source / file).read_text()
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", code):
            raise SystemExit("proof escape in " + file)
        target = temp / file
        target.write_text(code)
        print("CHECK", file, flush=True)
        p = subprocess.run(["lean", "-j1", "-DwarningAsError=true", str(target)],
                           cwd=temp, env=env, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=600)
        print("FILE", file, "EXIT", p.returncode, flush=True)
        print(p.stdout, flush=True)
        if p.returncode:
            failed = True
            continue
        rows = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                          p.stdout, re.M)
        expected = {namespace + "." + n for n in names}
        if len(rows) != len(expected) or {n for n, _ in rows} != expected:
            raise SystemExit("missing or duplicate declaration audit in " + file)
        for name, axioms in rows:
            actual = {a.strip() for a in axioms.split(",") if a.strip()}
            if not actual <= ALLOWED:
                raise SystemExit("nonstandard axiom in " + name + ": " + axioms)
if failed:
    raise SystemExit("one or more Lean files failed")
print("PASS 19 exact declaration audits; standard axioms only", flush=True)

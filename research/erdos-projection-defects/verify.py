#!/usr/bin/env python3
"""Compile exact sources in a fresh directory and audit transitive axioms."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

CORE = {
    "ReflectionCuts650.lean": ("Erdos650ReflectionCuts", [
        "lower_reflection_omits_second", "upper_reflection_omits_first",
        "spans_of_bounded_strides"]),
    "ReflectionSaturation650.lean": ("Erdos650ReflectionSaturation", [
        "saturation_obstruction"]),
}
MATHLIB = {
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
parser.add_argument("--mathlib", type=Path)
parser.add_argument("--scope", choices=["core", "mathlib", "all"], default="all")
args = parser.parse_args()
expected_files = CORE if args.scope == "core" else MATHLIB if args.scope == "mathlib" else CORE | MATHLIB
source = Path(__file__).resolve().parent
libraries = []
if args.scope != "core":
    if args.mathlib is None:
        parser.error("--mathlib is required for the mathlib and all scopes")
    mathlib = args.mathlib.resolve()
    pin = subprocess.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True).strip()
    if pin != "0df444a360eaa60ab8c11dca51a86af692955474":
        raise SystemExit("wrong Mathlib pin: " + pin)
    libraries = [mathlib / ".lake/build/lib/lean",
                 *sorted((mathlib / ".lake/packages").glob("*/.lake/build/lib/lean"))]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
if "version 4.33.1," not in version:
    raise SystemExit("wrong compiler: " + version)
print(version, flush=True)
print("SCOPE", args.scope, flush=True)
env = os.environ.copy()
failed = False
with tempfile.TemporaryDirectory(prefix="erdos-projection-audit-") as temp:
    temp = Path(temp)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [temp, *libraries]))
    for file in expected_files:
        code = (source / file).read_text()
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", code):
            raise SystemExit("proof escape in " + file)
        (temp / file).write_text(code)
    for file, (namespace, names) in expected_files.items():
        target = temp / file
        print("CHECK", file, flush=True)
        try:
            p = subprocess.run(["lean", "-j1", "-DwarningAsError=true",
                                "-o", str(target.with_suffix(".olean")), str(target)],
                               cwd=temp, env=env, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=600)
        except subprocess.TimeoutExpired as error:
            print("FILE", file, "EXIT 124 (600-second timeout)", flush=True)
            output = error.stdout or ""
            print(output.decode(errors="replace") if isinstance(output, bytes) else output, flush=True)
            failed = True
            continue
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
    raise SystemExit("one or more Lean files failed in scope " + args.scope)
count = sum(len(names) for _, names in expected_files.values())
print(f"PASS {count} exact declaration audits in scope {args.scope}; standard axioms only", flush=True)

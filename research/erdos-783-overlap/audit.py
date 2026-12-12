#!/usr/bin/env python3
"""Require every named axiom report and reject missing/nonstandard reports."""
from pathlib import Path
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = ["ScalarRepair", "Incidence", "SharpBridges", "WeightMoments", "RepairGeometry", "Integration"]

def check(log, expected):
    reports = {}
    pattern = r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for match in re.finditer(pattern, log):
        name, body = match.group(1), match.group(2)
        if name in reports:
            raise ValueError("duplicate axiom report: " + name)
        reports[name] = set() if body is None else {x.strip() for x in body.split(",") if x.strip()}
    if set(reports) != set(expected):
        raise ValueError("axiom target mismatch: " + str((set(expected)-set(reports),set(reports)-set(expected))))
    for name, axioms in reports.items():
        if not axioms <= ALLOWED:
            raise ValueError("nonstandard axioms for " + name + ": " + str(axioms-ALLOWED))
    return len(reports)

def self_test():
    good = "'A' does not depend on any axioms\n'B' depends on axioms: [propext, Quot.sound]\n"
    check(good, ["A","B"])
    for bad in ["",good+good,good.replace("Quot.sound","sorryAx"),good.replace("'B'","'C'")]:
        try:
            check(bad, ["A","B"])
        except ValueError:
            pass
        else:
            raise ValueError("audit negative control accepted")

if __name__ == "__main__":
    self_test()
    targets = []
    for mod in MODULES:
        source = Path(mod+".lean").read_text()
        if re.search(r"\b(sorry|admit|native_decide)\b", source):
            raise ValueError("forbidden proof admission/evaluator in "+mod)
        for name in re.findall(r"#print axioms\s+([A-Za-z0-9_.]+)", source):
            targets.append(name if "." in name else "Erdos783."+name)
    if len(targets) != len(set(targets)):
        raise ValueError("duplicate audit declarations")
    count = check(Path(sys.argv[1]).read_text(), targets)
    print(f"PASS {count} named axiom reports; four negative audit controls rejected")

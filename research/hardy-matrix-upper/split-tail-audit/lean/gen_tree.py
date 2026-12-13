"""Regenerate the `tree` term in SplitTail/Cover.lean from ../independent/boxes-50767eb.json,
using the original checker's deterministic split rule (wider side at floor((lo+hi)/2))."""
import json, os, sys
sys.setrecursionlimit(10000)
here = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(os.path.join(here, "..", "independent", "boxes-50767eb.json")))
B = int(d["B"]); leaf = {tuple(map(int, b[1:5])): b[0] for b in d["boxes"]}
def build(ml, mr, ql, qr):
    k = (ml, mr, ql, qr)
    if k in leaf: return "Tree.acc" if leaf[k] == "A" else "Tree.prn"
    if mr - ml >= qr - ql:
        c = (ml + mr) >> 1; return f"(Tree.sm {c} {build(ml, c, ql, qr)} {build(c, mr, ql, qr)})"
    c = (ql + qr) >> 1; return f"(Tree.sq {c} {build(ml, mr, ql, c)} {build(ml, mr, c, qr)})"
print(build(B // 4, 4 * B // 5 + 1, 0, B))

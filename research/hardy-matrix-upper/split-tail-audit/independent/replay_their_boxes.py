import json, sys, time
from fractions import Fraction as Fr
from split_tail_check import *
d = json.load(open(__import__('os').path.join(__import__('os').path.dirname(__file__), 'boxes-50767eb.json'))); B = int(d['B'])
F4 = F4_upper(37)
M0, M1 = Fr(1, 4), Fr(4 * B // 5 + 1, B)
# ---- coverage: containment, interior-disjointness, total area ----
boxes = [(b[0], *map(int, b[1:5])) for b in d['boxes']]
area = 0
for t, a, bb, c, dd in boxes:
    assert B // 4 <= a < bb <= 4 * B // 5 + 1 and 0 <= c < dd <= B
    area += (bb - a) * (dd - c)
assert area == (4 * B // 5 + 1 - B // 4) * B, "area mismatch"
for i in range(len(boxes)):
    for j in range(i + 1, len(boxes)):
        _, a, b_, c, d_ = boxes[i]; _, a2, b2, c2, d2 = boxes[j]
        assert min(b_, b2) <= max(a, a2) or min(d_, d2) <= max(c, c2), ("overlap", i, j)
print("coverage OK: %d closed boxes, disjoint interiors, exact total area of the strip [1/4, %s] x [0,1]" % (len(boxes), float(M1)))
# ---- pruned boxes: necessary condition q^2 (1-m) <= m fails on whole box ----
P = [b for b in boxes if b[0] == 'P']
for _, a, b_, c, d_ in P:
    m1, q0 = Fr(b_, B), Fr(c, B)
    assert q0 * q0 * (1 - m1) > m1
print("pruned OK:", len(P))
A = [b for b in boxes if b[0] == 'A']
t = time.time(); fails = []; worst = None
for k, (_, a, b_, c, d_) in enumerate(A):
    ok, marg = check_box(Fr(a, B), Fr(b_, B), Fr(c, B), Fr(d_, B), F4)
    if not ok: fails.append((a, b_, c, d_, marg))
    if marg is not None and (worst is None or marg < worst[0]): worst = (marg, (a / B, b_ / B, c / B, d_ / B))
print("accepted boxes re-certified independently: %d / %d, fails=%d, worst margin (h^4 - bound) %.3e at %s, %.1fs"
      % (len(A) - len(fails), len(A), len(fails), worst[0], worst[1], time.time() - t))
print("fails:", fails[:10])

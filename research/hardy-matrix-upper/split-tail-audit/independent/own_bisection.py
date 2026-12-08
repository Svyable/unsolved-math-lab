import sys, time
from fractions import Fraction as Fr
from split_tail_check import *
N = int(sys.argv[1]); mlo = Fr(sys.argv[2]) if len(sys.argv) > 2 else Fr(1, 4); mhi = Fr(sys.argv[3]) if len(sys.argv) > 3 else Fr(4, 5)
F4 = F4_upper(N)
QMIN = Fr(sys.argv[4]) if len(sys.argv) > 4 else Fr(0)
stack = [(mlo, mhi, QMIN, Fr(1), 0)]; acc = pr = 0; fails = []; maxd = 0; t = time.time()
while stack:
    m0, m1, q0, q1, dpt = stack.pop()
    if q0 * q0 * (1 - m1) > m1: pr += 1; continue
    ok, _ = check_box(m0, m1, q0, q1, F4)
    if ok: acc += 1; maxd = max(maxd, dpt); continue
    if dpt >= 22: fails.append((float(m0), float(m1), float(q0), float(q1))); continue
    if m1 - m0 >= q1 - q0:
        c = (m0 + m1) / 2; stack += [(m0, c, q0, q1, dpt + 1), (c, m1, q0, q1, dpt + 1)]
    else:
        c = (q0 + q1) / 2; stack += [(m0, m1, q0, c, dpt + 1), (m0, m1, c, q1, dpt + 1)]
    if len(fails) > 20: break
print(dict(N=N, m=(str(mlo), str(mhi)), qmin=str(QMIN), accepted=acc, pruned=pr, depth=maxd, unresolved=len(fails), secs=round(time.time() - t, 1)), fails[:5])

"""Exact controls for the balanced-grid refinement. These are not proof premises."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import runpy

def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)

base = runpy.run_path(str(Path(__file__).parent.parent / "erdos-650-half-cut/check.py"))
old = list(base["energy_cases"](13))
new = []
removed = []
for row in old:
    s,t,l,m,r,i,j,c = row
    b = m-(s-t)
    if l == r and 4*c > max(0,l-1)*(l*r-c+1)+6*b:
        removed.append(row)
    else:
        new.append(row)
expected = {
    (13,t,4,4,4,i,4-i,c)
    for t,c in [(13,11),(12,10)]
    for i in [1,2,3]
}
require(len(old) == 51 and set(removed) == expected and len(new) == 45, "exact frontier change")
require((13,13,4,4,4,2,2,10) in new, "the principal thirteen wall must remain")

checked = 0
for h in range(5):
    for left in combinations(range(9), h):
        for right0 in combinations(range(9), h):
            right = [20+x for x in right0]
            fibers = Counter(z-u for u in left for z in right)
            full = [d for d,e in fibers.items() if e == h]
            require(len(full) <= 1, "unique full fiber")
            if full:
                require(full[0] == min(right)-min(left), "least-element identification")
            clashes = sum(e*(e-1) for e in fibers.values())
            require(clashes <= max(0,h-1)*(h*h-len(fibers)+1), "balanced energy")
            checked += 1

# Without the square-grid hypothesis there can be several full fibers.
left,right = [0,1],[20,21,22,23]
fibers = Counter(z-u for u in left for z in right)
clashes = sum(e*(e-1) for e in fibers.values())
require(sum(e == len(left) for e in fibers.values()) == 3, "unbalanced full fibers")
require(clashes > (len(left)-1)*(len(left)*len(right)-len(fibers)+1), "unbalanced falsifier")

# The older abstract multiplicity model genuinely allowed two full fibers.
abstract = [4,4]+[1]*8
require(sum(abstract) == 16 and len(abstract) == 10, "abstract profile")
require(sum(e*(e-1) for e in abstract) > 3*(16-10+1), "unique-full hypothesis is essential")
print("PASS", checked, "balanced grids;", len(old), "to", len(new), "thirteen profiles;", len(removed), "removed")

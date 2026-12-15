"""Independent exact finite tests for the K3b rigidity theorem. -O safe."""
from itertools import permutations

def ensure(p, msg):
    if not p:
        raise RuntimeError(msg)

total = 0
extremizers = {}
for b in (3, 4, 5):
    pairs = [(i, j) for i in range(b) for j in range(b) if i != j]
    triples = list(permutations(range(b), 3))
    count = 0
    for bits in range(1 << (3*b)):
        cols = [[(bits >> (row*b + i)) & 1 for i in range(b)] for row in range(3)]
        f, g, h = cols
        p2 = sum(f[i] == g[j] for i, j in pairs)
        p2 += sum(f[i] == h[j] for i, j in pairs)
        p2 += sum(g[i] == h[j] for i, j in pairs)
        p3 = sum(f[i] == g[j] == h[k] for i, j, k in triples)
        baseline = b*(b-1)
        ensure((p2 == baseline) == (p3 == 0), f"baseline iff: b={b}, bits={bits}")
        d = b
        numerator = 3*b*d*d - d*p2 + p3
        optimum = 3*b*d*d - baseline*d
        ensure(numerator <= optimum, f"upper: b={b}, bits={bits}")
        ensure((numerator == optimum) == (p3 == 0), f"rigidity: b={b}, bits={bits}")
        count += p3 == 0
        total += 1
    extremizers[b] = count
    pinned = [1]*b, [1 if j == 0 else 0 for j in range(b)], [0]*b
    f, g, h = pinned
    ensure(g[0] != g[1], f"nonrow witness: b={b}")
    ensure(not any(f[i] == g[j] == h[k] for i,j,k in triples), f"pinned triple: b={b}")
    ensure(count > 6, f"non-row-split extremizers should exist: b={b}")
b, d = 4, 1
p2 = 3*b*(b-1)
p3 = b*(b-1)*(b-2)
ensure(2*d == b-2 and p3 != 0, "boundary strictness control")
ensure(3*b*d*d - d*p2 + p3 == 3*b*d*d - b*(b-1)*d,
       "boundary equality with positive triples")
ensure(total == (2**9 + 2**12 + 2**15), "enumeration coverage")
print(f"PASS exhaustive {total} colorings; counts {extremizers}; strict-boundary falsifier")

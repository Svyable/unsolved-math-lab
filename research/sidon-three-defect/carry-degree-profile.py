"""Load profile vs cell position (companion to carry-degree-concentration.py).

Replays the load-by-edge-distance table: for the quadratic model,
mean incident-collision load rises smoothly from ~K/2 for marks at the
cell centre (f/p ~ 1/2) to ~0.94K for marks at the cell edges
(f/p ~ 0 or 1), identically at p=10007 and p=100003 (K=64).
Mechanism (empirical): edge marks are carry-prone at nearly every scale.

Run: python3 carry-degree-profile.py
"""
import numpy as np

src = open("carry-degree-concentration.py").read().split("for p, Ks in")[0]
ns = {}
exec(src, ns)
degrees = ns["degrees"]

for p, K in ((10007, 64), (100003, 64)):
    loads, total = degrees(p, K)
    f = np.array([(i * i) % p for i in range(p)], dtype=float) / p
    e = np.abs(f - 0.5)
    print(f"p={p} K={K}: corr(load, |f/p-1/2|) = "
          f"{np.corrcoef(loads, e)[0, 1]:.3f}")
    qs = np.quantile(e, np.linspace(0, 1, 11))
    for j in range(10):
        m = (e >= qs[j]) & (e <= qs[j + 1] if j == 9 else e < qs[j + 1])
        print(f"   |f-1/2| in [{qs[j]:.2f},{qs[j + 1]:.2f}]: "
              f"mean load {loads[m].mean():.1f} (load/K={loads[m].mean() / K:.2f})")
print("DONE")

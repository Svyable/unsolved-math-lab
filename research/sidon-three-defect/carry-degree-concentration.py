"""Degree concentration for multiscale quadratic carries (Sidon #30).

Question (from MULTISCALE-QUADRATIC-CARRIES.md): do incident collision
degrees concentrate across a growing but sublinear band of columns?
The 8d7fc7d deletion floor 1/12 uses the worst-case degree cap
max load <= 2(K+1).  If the max load concentrates near the mean
2K/3, the same counting gives floor -> (Kp/6) / (2K/3) = p/4.

For the quadratic model f(i) = i^2 mod p, a_i = p*i + f(i):
build the column dictionaries exactly as in multiscale-carry-replay.py,
sum collisions over adjacent pairs 1 <= k <= K, and record the load
(number of counted collisions incident to each mark).  Report mean,
max, high quantiles, max/K, and the implied deletion floor
total_collisions / max_load (each deleted mark addresses at most its
load of collisions; every counted collision needs an incident deletion).

Also simulate the Binomial(2(K+1), 1/3) heuristic max over p draws
(each incident pair collides with prob ~1/3: 1/6 up + 1/6 down,
one-side exclusive) for comparison.

Run: python3 carry-degree-concentration.py
"""
import numpy as np

rng = np.random.default_rng(20261210)


def degrees(p, K, A=1, B=0, C=0):
    f = [(A * i * i + B * i + C) % p for i in range(p)]
    cols = []
    for k in range(1, K + 2):
        d = {k * p + f[i + k] - f[i]: (i, i + k) for i in range(p - k)}
        assert len(d) == p - k
        cols.append(d)
    loads = [0] * p
    hit = set()
    total = 0
    for k in range(1, K + 1):
        U, V = cols[k - 1], cols[k]
        common = U.keys() & V.keys()
        total += len(common)
        for dist in common:
            u, v = U[dist], V[dist]
            for pair in (u, v):
                assert pair not in hit
                hit.add(pair)
            for i in set(u + v):
                loads[i] += 1
    assert max(loads) <= 2 * (K + 1)
    return np.array(loads), total


for p, Ks in ((10007, (4, 8, 16, 32)), (100003, (8,))):
    for K in Ks:
        loads, total = degrees(p, K)
        mean = loads.mean()
        mx = loads.max()
        q99 = np.quantile(loads, 0.99)
        q999 = np.quantile(loads, 0.999)
        frac_ge_K = float(np.mean(loads >= K))
        # Binomial heuristic max over p draws
        sim = rng.binomial(2 * (K + 1), 1 / 3, size=p)
        print(f"p={p} K={K}: total={total} (~{total / p:.3f} p, "
              f"K/6={K / 6:.3f})")
        print(f"   mean load={mean:.2f} (2K/3={2 * K / 3:.2f})  "
              f"max={mx}  max/K={mx / K:.3f}  (worst-case cap 2(K+1)={2 * (K + 1)})")
        print(f"   q99={q99:.0f} q99.9={q999:.0f} frac(load>=K)={frac_ge_K:.4f}  "
              f"Binom(2(K+1),1/3) sim max={sim.max()} mean={sim.mean():.2f}")
        print(f"   implied deletion floor: total/max = {total / mx:.0f} "
              f"= {total / mx / p:.4f} p  (vs 1/12 = 0.0833 p)")
print("DONE")

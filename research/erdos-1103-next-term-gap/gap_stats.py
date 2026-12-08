"""Erdos #1103 diagnostics for the greedy sequence (floating point; heuristic evidence only).

For each prefix A_k of the greedy sequence, delta(A_k) = (1/4) prod_{odd p} (1 - (1 + r_p(A_k))/p^2)
is the density of legal one-point extensions (eponym/erdos/squarefree-extension-pressure.md).
We truncate the product at primes <= P (the omitted factor lies in [1 - (k+1) sum_{p>P} p^-2, 1]),
and report the normalized gap  g_k * delta(A_k),  g_k = a_{k+1} - a_k  (an exact integer).
Also reports the minimum delta_k over all admissible k-sets and fits log a_k against sqrt(k)/log k.
Usage: python3 gap_stats.py g.txt [P]"""
import math, sys, statistics

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]

A = [int(l.split()[1]) for l in open(sys.argv[1])]
P = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
pr = [p for p in primes_upto(P) if p > 2]
tail = sum(1.0 / (p * p) for p in primes_upto(2 * 10 ** 6) if p > P) + 1.0 / (2 * 10 ** 6)
res = {p: set() for p in pr}
logd = math.log(0.25) + sum(math.log(1 - 1.0 / (p * p)) for p in pr)
rows = []
for k, a in enumerate(A, 1):
    for p in pr:
        m = p * p; r = a % m
        if r not in res[p]:
            n = len(res[p]); res[p].add(r)
            logd += math.log(1 - (2 + n) / m) - math.log(1 - (1 + n) / m)
    logmin = math.log(0.25) + sum(math.log(1 - (1 + min(k, (p * p - 1) // 2)) / (p * p)) for p in pr)
    if k < len(A):
        g = A[k] - a
        rows.append((k, a, g, -logd, -logmin, g * math.exp(logd)))
print("tail factor lower bound at last k: %.6f" % (1 - len(A) * tail))
print("%6s %12s %10s %10s %10s %9s %8s" % ("k", "a_k", "gap", "-ln d(A)", "-ln d_k", "gap*d(A)", "c_eff"))
for t in rows[99::100]:
    k = t[0]; ceff = math.log(t[1]) / (math.sqrt(k) / math.log(k))
    print("%6d %12d %10d %10.3f %10.3f %9.3f %8.3f" % (t[0], t[1], t[2], t[3], t[4], t[5], ceff))
v = [t[5] for t in rows]
w = [t[5] for t in rows if t[0] > 100]
print("normalized gaps g*delta(A_k): n=%d mean=%.3f median=%.3f max=%.3f (k=%d)" % (
    len(v), statistics.mean(v), statistics.median(v), max(v), max(rows, key=lambda t: t[5])[0]))
print("  restricted to k>100: mean=%.3f median=%.3f  [Exp(1) model: mean 1, median ln2=0.693]" % (statistics.mean(w), statistics.median(w)))
# empirical tail vs Exp(1): fraction with normalized gap > t
for t in (1, 2, 3, 4, 5):
    print("  P(gap*delta > %d): observed %.4f, Exp(1) %.4f" % (t, sum(1 for x in w if x > t) / len(w), math.exp(-t)))
print("c0 = 4 log(1+sqrt2) = %.4f" % (4 * math.log(1 + math.sqrt(2))))
k = len(A)
print("saturation r_p(A_k) vs min(k,(p^2-1)/2):", [(p, len(res[p]), min(k, (p * p - 1) // 2)) for p in pr[:14]])

"""Ratio  count(X) / (X * delta(A_k))  for the exact dyadic legal counts from legal_count.c.
delta(A_k) is the truncated Euler product over odd p <= 3000 (floating point, diagnostic only).
Usage: python3 li_ratio.py g.txt legal_counts.txt"""
import sys, math
def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(3, n + 1) if s[i]]
A = [int(l.split()[1]) for l in open(sys.argv[1])]
rows = sorted(tuple(map(int, l.split())) for l in open(sys.argv[2]))
pr = primes_upto(3000)
def delta(k):
    d = 0.25
    for p in pr: d *= 1 - (1 + len(set(a % (p * p) for a in A[:k]))) / (p * p)
    return d
cache = {}
print("%5s %3s %12s %12s %12s %8s" % ("k", "i", "X", "count", "X*delta", "ratio"))
for k, i, X, c in rows:
    if k not in cache: cache[k] = delta(k)
    e = X * cache[k]
    print("%5d %3d %12d %12d %12.1f %8.3f" % (k, i, X, c, e, c / e))

"""Evaluate the explicit gap bound of Theorem G (NEXT-TERM-GAP.md, section 3) for a k-element seed.

Worst case over all admissible seeds of size k: f_p <= k+1 for z < p <= w.  Parameters:
  z = ceil(sqrt(2k+2)),  w = 4(k+1),  W = 4 * prod_{3<=p<=z} p^2,
  lam = sum_{z<p<=w} (k+1)/p^2,  Pi >= exp(-2 lam),  m = least odd integer >= e^2 lam + 3,
  Phi = (k+1) * #{z<p<=w},  R = sum_{j<=m+1} Phi^j / j!,
  E1 = (12 (k+1) R W / Pi)^2 + 1,  E2 = 6 (k+1) W / Pi.
Gap bound: next legal term <= M + E1 + E2*sqrt(M) + 1.  Logs in floating point (illustration only;
the theorem's statement exp(C sqrt k) rests on the written asymptotic estimate, not on this table)."""
import math

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]

PR = primes_upto(4 * 10 ** 6 + 8)
def logsumexp(xs):
    m = max(xs); return m + math.log(sum(math.exp(x - m) for x in xs))

print("%9s %6s %8s %6s %10s %10s %12s %10s" % ("k", "z", "lam", "m", "log W", "log R", "log E1", "logE1/sqrtk"))
for k in [1, 10, 100, 1000, 10 ** 4, 10 ** 5, 10 ** 6]:
    z = math.isqrt(2 * k + 2)
    if z * z < 2 * k + 2: z += 1
    w = 4 * (k + 1)
    logW = math.log(4) + sum(2 * math.log(p) for p in PR if 3 <= p <= z)
    mid = [p for p in PR if z < p <= w]
    lam = sum((k + 1) / (p * p) for p in mid)
    logPi = -2 * lam
    m = math.ceil(math.e ** 2 * lam + 3)
    if m % 2 == 0: m += 1
    Phi = (k + 1) * len(mid)
    logR = logsumexp([j * math.log(Phi) - math.lgamma(j + 1) for j in range(m + 2)]) if Phi > 0 else 0.0
    logE1 = 2 * (math.log(12 * (k + 1)) + logR + logW - logPi)
    print("%9d %6d %8.3f %6d %10.2f %10.2f %12.2f %10.2f" % (k, z, lam, m, logW, logR, logE1, logE1 / math.sqrt(k)))

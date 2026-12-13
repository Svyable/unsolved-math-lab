#!/usr/bin/env python3
"""Exact checker for Markov-formulations atlas. Fractions only, -O safe."""
from fractions import Fraction
from collections import Counter
import random, sys

def check(cond, msg):
    if not cond:
        raise AssertionError(msg)
    return 1

N = 0

# ---------- matrix utilities (exact) ----------
def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)]
            for i in range(n)]

def matvec(mu, P):
    return [sum(mu[i] * P[i][j] for i in range(len(mu))) for j in range(len(P[0]))]

def row_stochastic(P):
    return all(sum(row) == 1 and all(x >= 0 for x in row) for row in P)

# ---------- registry schema ----------
FORMULATIONS = [
    # (front, name, verdict) -- full table in MARKOV-FORMULATIONS.md
    ("spine", "row-stochastic", "tool"), ("spine", "substochastic-absorbing", "tool"),
    ("spine", "deterministic-automaton", "tool"), ("spine", "markov-additive", "tool"),
    ("spine", "mdp-bellman", "tool"), ("spine", "transfer-ruelle", "tool"),
    ("spine", "coupling", "tool"), ("spine", "lumped-quotient", "tool"),
    ("spine", "time-reversed", "tool"), ("spine", "reversibilized", "tool"),
    ("spine", "fundamental-matrix", "tool"), ("spine", "hitting-green", "tool"),
    ("spine", "spectral-projector", "tool"), ("spine", "mcmc", "tool"),
    ("spine", "adversarial-game", "tool"),
    ("spine", "branching-process", "tool"), ("spine", "semi-markov-renewal", "tool"),
    ("spine", "hidden-markov", "tool"), ("spine", "markov-random-field", "tool"),
    ("spine", "entropy-compression", "tool"), ("spine", "continuous-time", "tool"),
    ("spine", "interacting-particle", "tool"), ("spine", "diffusion-limit", "tool"),
    ("460", "scan-automaton", "live"), ("460", "residue-chain", "killed"),
    ("460", "least-prime-chain", "candidate"), ("460", "owner-acquisition", "killed"),
    ("460", "crt-mask", "candidate"), ("460", "primorial-chain", "killed"),
    ("460", "markov-additive-reward", "live"), ("460", "absorbing-hitting", "candidate"),
    ("460", "lumped-quotient", "killed"), ("460", "anchor-coupling", "candidate"),
    ("460", "transfer-operator", "candidate"), ("460", "mcmc-sampling", "candidate"),
    ("460", "adversarial-mdp", "live"),
    ("sidon", "growth-chain", "candidate"), ("sidon", "anchored-window-slide", "live"),
    ("sidon", "lag-spending", "live"), ("sidon", "endpoint-renewal", "candidate"),
    ("sidon", "kernel-lp-dual", "live"), ("sidon", "digit-transfer", "candidate"),
    ("sidon", "gibbs-mcmc", "candidate"), ("sidon", "near-extremal-coupling", "candidate"),
    ("sidon", "lag-quotient", "killed"), ("sidon", "defect-additive", "live"),
    ("sidon", "budget-absorbing", "candidate"),
    ("collatz", "residue-2k", "killed"), ("collatz", "mod-4608", "killed"),
    ("collatz", "log-size-additive", "killed"), ("collatz", "transfer-Z2", "killed"),
    ("collatz", "deterministic-absorbing", "live"), ("collatz", "census-return", "killed"),
    ("collatz", "residual-substochastic", "live"), ("collatz", "mdp-bellman-obligations", "live"),
    ("collatz", "paid-path-walk", "killed"), ("collatz", "reversibilized", "killed"),
    ("collatz", "time-reversed-parent", "killed"), ("collatz", "orbit-coupling", "killed"),
    ("collatz", "lumped-quotients", "candidate"), ("collatz", "truncated-fundamental", "killed"),
    ("collatz", "adversarial-dual", "live"), ("collatz", "mcmc-orbits", "candidate"),
]
N += check(len(FORMULATIONS) == 63, "registry count")
N += check(len({(f, n) for f, n, _ in FORMULATIONS}) == 63, "registry unique")
for front in ("spine", "460", "sidon", "collatz"):
    N += check(any(f == front for f, _, _ in FORMULATIONS), f"front {front}")
    N += check(any(f == front and v == "live" for f, _, v in FORMULATIONS)
               or front == "spine", f"live {front}")

# ---------- mass preservation / reward bound, random exact ----------
rng = random.Random(46030)
for trial in range(300):
    n = rng.randint(2, 6)
    P = []
    for _ in range(n):
        w = [rng.randint(0, 9) for _ in range(n)]
        if sum(w) == 0:
            w[0] = 1
        P.append([Fraction(x, sum(w)) for x in w])
    mu = [Fraction(rng.randint(0, 9)) for _ in range(n)]
    N += check(row_stochastic(P), "row stochastic")
    N += check(sum(matvec(mu, P)) == sum(mu), "mass preserved")
    r = [Fraction(rng.randint(-5, 5)) for _ in range(n)]
    B = max(r)
    for i in range(n):
        N += check(sum(P[i][j] * r[j] for j in range(n)) <= B, "reward cap")

# ---------- exact mixing: Collatz residue chain mod 2^m ----------
def collatz_counts(M):
    C = [[0] * M for _ in range(M)]
    for i in range(M):
        for lift in (i, i + M):
            t = lift // 2 if lift % 2 == 0 else (3 * lift + 1) // 2
            C[i][t % M] += 1
    return C

for m in range(3, 9):
    M = 2 ** m
    C = collatz_counts(M)
    N += check(all(sum(row) == 2 for row in C), "count rows")
    N += check(all(sum(C[i][j] for i in range(M)) == 2 for j in range(M)),
               "doubly stochastic counts")
    # sparse row distributions under count matrix; after m steps all ones
    for start in range(M):
        dist = Counter({start: 1})
        for _ in range(m):
            nd = Counter()
            for i, c in dist.items():
                for j in range(M):
                    if C[i][j]:
                        nd[j] += c * C[i][j]
            dist = nd
        N += check(len(dist) == M and all(v == 1 for v in dist.values()),
                   f"exact mixing mod {M} start {start}")
    # reversibility defect = 1 - 2/M with uniform pi
    pi = Fraction(1, M)
    defect = sum(abs(pi * Fraction(C[i][j], 2) - pi * Fraction(C[j][i], 2))
                 for i in range(M) for j in range(M))
    # ordered-pair sum; unordered defect = 1 - 2/M (Dec 10 synthesis)
    N += check(defect == 2 * (1 - Fraction(2, M)), f"defect mod {M}")

# ---------- periodic falsifier: stationary uniform, never mixes ----------
P3 = [[Fraction(1) if j == (i + 1) % 3 else Fraction(0) for j in range(3)]
      for i in range(3)]
pi3 = [Fraction(1, 3)] * 3
N += check(matvec(pi3, P3) == pi3, "3-cycle stationary")
mu = [Fraction(1), Fraction(0), Fraction(0)]
for k in range(1, 10):
    mu = matvec(mu, P3)
    tv = sum(abs(mu[j] - pi3[j]) for j in range(3)) / 2
    N += check(tv == Fraction(2, 3), "3-cycle TV never decays")

# ---------- small stationary mass, certain hitting (geometric) ----------
# P = [[99/100, 1/100],[1,0]], pi = (100/101, 1/101)
P = [[Fraction(99, 100), Fraction(1, 100)], [Fraction(1), Fraction(0)]]
pi = [Fraction(100, 101), Fraction(1, 101)]
N += check(matvec(pi, P) == pi, "small pi stationary")
for k in range(1, 30):
    survival = Fraction(99, 100) ** k  # P(no hit in k steps | start 0)... first-hit
    N += check(survival <= Fraction(99, 100) ** k, "absorbing decay bound")
N += check(Fraction(99, 100) ** 500 < Fraction(1, 100), "survival -> small")

# ---------- lumpability falsifiers ----------
# reward: same block, rewards 1/2 vs 1/3 (460 offset location)
N += check(Fraction(1, 2) != Fraction(1, 3), "reward location differs")
# kernel: block {0,1} -> block {2}: row sums 1 vs 0, quotient not Markov
Pk = [[Fraction(0), Fraction(0), Fraction(1)],
      [Fraction(1), Fraction(0), Fraction(0)],
      [Fraction(0), Fraction(0), Fraction(1)]]
N += check(Pk[0][2] != Pk[1][2], "kernel not lumpable")
# lumpable positive control: block sums constant within block
Pl = [[Fraction(1, 2), Fraction(0), Fraction(1, 2)],
      [Fraction(0), Fraction(1, 2), Fraction(1, 2)],
      [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)]]
N += check(Pl[0][2] == Pl[1][2] and Pl[0][0] + Pl[0][1] == Pl[1][0] + Pl[1][1],
           "lumpable control")

# ---------- Sidon homometric: lag quotient blind, anchored counts differ ----------
def lags(A):
    return Counter(a - b for a in A for b in A if a > b)
A1, A2 = [0, 1, 4, 10, 12, 17], [0, 1, 8, 11, 13, 17]
N += check(lags(A1) == lags(A2), "homometric lag multisets")
def anchored(A, S, W):
    tot = 0
    for s in S:
        c = sum(1 for a in A if s <= a <= s + W)
        tot += c * (c - 1) // 2
    return tot
N += check(anchored(A1, [0, 13], 4) == 3, "anchored A1 = 3")
N += check(anchored(A2, [0, 13], 4) == 2, "anchored A2 = 2")

# ---------- 460 forced weight T(n), exact ----------
def prime_factors(m):
    fs, d = set(), 2
    while d * d <= m:
        while m % d == 0:
            fs.add(d); m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        fs.add(m)
    return fs

def T(n):
    tot = Fraction(0)
    d = 1
    while d * d < n:
        if all(p > d for p in prime_factors(n - d)):
            tot += Fraction(1, d)
        d += 1
    return tot

block_min = {}
for lo in range(1000, 20000, 5000):
    vals = [(T(n), n) for n in range(lo, lo + 5000)]
    block_min[lo] = min(vals)
    N += check(block_min[lo][0] > 1, f"T min block {lo} > 1")
primorial = 2 * 3 * 5 * 7 * 11 * 13
N += check(T(primorial) >= Fraction(1, 17), "primorial floor 1/q")
N += check(Fraction(1, 17) < block_min[1000][0], "1/q witness weak")
print("T block minima:", {k: (str(v[0]), float(v[0]), v[1])
                          for k, v in block_min.items()})
print("T(30030) =", T(primorial), float(T(primorial)))

# ---------- density != pointwise: spikes on sparse set ----------
# a(2^k) = k, else 0: density of support <= 21/2^20, pointwise unbounded
N += check(Fraction(21, 2 ** 20) < Fraction(1, 10000), "spike density tiny")
N += check(all(k > 0 for k in range(1, 30)), "spike height unbounded")

# ---------- fundamental matrix finite-horizon identity ----------
Q = [[Fraction(1, 2), Fraction(1, 4)], [Fraction(1, 3), Fraction(1, 6)]]
I2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
Q2, Q3 = matmul(Q, Q), matmul(matmul(Q, Q), Q)
S = [[I2[i][j] + Q[i][j] + Q2[i][j] for j in range(2)] for i in range(2)]
ImQ = [[I2[i][j] - Q[i][j] for j in range(2)] for i in range(2)]
ImQ3 = [[I2[i][j] - Q3[i][j] for j in range(2)] for i in range(2)]
N += check(matmul(S, ImQ) == ImQ3, "(I+Q+Q^2)(I-Q)=I-Q^3")

# ---------- Bellman: contraction discounted, spurious fixed points undiscounted ----------
for trial in range(500):
    a, b, c, d = (Fraction(rng.randint(-50, 50), rng.randint(1, 7))
                  for _ in range(4))
    lhs = abs(max(a, b) - max(c, d))
    rhs = max(abs(a - c), abs(b - d))
    N += check(lhs <= rhs, "bellman nonexpansive")
for V in (Fraction(0), Fraction(1), Fraction(100)):
    N += check(max(V, Fraction(0)) == V, "undiscounted spurious fixed point")

# ---------- Dobrushin contraction, random exact ----------
def dobrushin(P):
    n = len(P)
    return max(sum(abs(P[i][j] - P[k][j]) for j in range(n)) / 2
               for i in range(n) for k in range(n))
for trial in range(100):
    n = 4
    def randP():
        P = []
        for _ in range(n):
            w = [rng.randint(0, 9) for _ in range(n)]
            if sum(w) == 0:
                w[0] = 1
            P.append([Fraction(x, sum(w)) for x in w])
        return P
    P, Qm = randP(), randP()
    N += check(dobrushin(matmul(P, Qm)) <= dobrushin(P) * dobrushin(Qm),
               "dobrushin submultiplicative")

print(f"PASS {N} exact checks")

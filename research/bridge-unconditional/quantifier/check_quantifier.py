#!/usr/bin/env python3
"""Controls for QuantifierBridge.lean. Survives python3 -O (no bare asserts)."""
import sys

def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

def spike(k, v):
    return lambda i: v if i == k else 0

def sum_to(a, N):
    return sum(a(i) for i in range(N))

# Positive: aggregate bound holds, pointwise fails (all k, B incl. boundaries)
for k in (0, 1, 5, 17):
    for B in (0, 1, 7, 100):
        a = spike(k, B + 1)
        for N in (0, 1, k, k + 1, k + 10):  # boundary N=k (spike excluded), N=k+1 (included)
            check(sum_to(a, N) <= B + 1, f"aggregate k={k} B={B} N={N}")
        check(sum_to(a, k) == 0, "spike not yet included at N=k")
        check(sum_to(a, k + 1) == B + 1, "spike included at N=k+1")
        check(a(k) > B, "pointwise violation at owner k")

# Positive: strict descent terminates; chain length = owner
for n in range(0, 50):
    steps, m = 0, n
    while m > 0:
        m -= 1; steps += 1
    check(steps == n, "strict descent terminates in n steps")

# Falsifier 1: non-strict export cycles forever (<= allows self-export / 2-cycle)
f = lambda x: 1 - x if x in (0, 1) else x
rank = lambda x: 0
check(all(rank(f(x)) <= rank(x) for x in range(10)), "<= export holds")
check(not any(rank(f(x)) < rank(x) for x in range(10)), "no strict step exists")
x, seen = 0, []
for _ in range(6):
    seen.append(x); x = f(x)
check(seen == [0, 1, 0, 1, 0, 1], "<= dynamics cycles, never terminates")

# Falsifier 2: somewhere != everywhere (parity)
P = lambda n: n % 2 == 0
for N in (0, 1, 10, 101):
    check(any(P(n) for n in range(N, N + 3)), "good arbitrarily far out")
check(not all(P(n) for n in range(10)), "not good everywhere")

# Falsifier 3: spikes coexist with zeros
a = lambda n: n if n % 2 == 0 else 0
for B in (0, 1, 1000):
    check(a(2 * (B + 1)) > B, "unbounded spike")
for N in (0, 1, 999):
    check(a(2 * N + 1) == 0 and 2 * N + 1 >= N, "infinitely-often zero")

# Boundary: B=0 spike is height 1 > 0 with total <= 1; empty sum = 0
check(spike(0, 1)(0) == 1 and sum_to(spike(0, 1), 0) == 0, "B=0/k=0/N=0 boundary")

print("ALL CONTROLS PASS (positive + falsifier + boundary)")
sys.exit(0)

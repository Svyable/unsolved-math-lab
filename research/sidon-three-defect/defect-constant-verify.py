#!/usr/bin/env python3
"""Exact (stdlib-only) verification for HZ-DEFECT-CONSTANT.md.

Usage: python3 defect-constant-verify.py <cert_m128_L6_R8.json>

Recomputes, from the pinned certificate's exact integer tables:
  * a, b, gamma^2 and the 769 covering inequalities (q = 0..768);
  * equality of the reduced fractions with the PR #40 unreduced
    BigInt fractions (cross-multiplication);
  * correctly-rounded float64 values of a, b, sigma, rho, gamma and the
    size of the float-rendering discrepancy vs the PR #40 printed doubles;
  * the endpoint cover slack delta = S_0 - 1 (exact);
  * the first-cell exact inequalities 2 a w0^2 > b m^2 p0^2 and the
    endpoint masses c_r = sigma * w0 / (m p0);
  * the cancellation algebra sigma*(b - 2 rho/3) == sqrt(ab) - 2 sqrt(2)/3
    (exact in reals; floats agree to rounding).

No Lean build, no network, no floats in the exact checks (floats are
used only to print decimal approximations and the rounding comparison).
"""
import json
import math
import sys
from fractions import Fraction as F

# PR #40, RENEWAL-GAP-IDENTITY.md section 4 (unreduced BigInt fractions).
A40 = F(132254557469390834319930999218688, 10**32)
B40 = F(8603455307081380931149379697264388,
         12800000000000000000000000000000000)


def main(path):
    j = json.load(open(path))
    R, m, L = j["R"], j["m"], j["L"]
    n = L * m
    lam = [F(x, j["lambda_den"]) for x in j["lambda"]]
    p = [[F(x, j["kernel_den"]) for x in row] for row in j["kernels"]]
    w = [[F(x, j["weight_den"]) for x in row] for row in j["weights"]]

    # a, b by the definitions in the HZ optimization README.
    a = m * sum(lam[r] * sum(x * x for x in p[r]) for r in range(R))
    b = F(1) + F(2, m) * sum(lam[r] * sum(x * x - 1 for x in w[r])
                             for r in range(R))
    print(f"R={R} m={m} L={L} n={n}")
    print(f"a = {a}")
    print(f"b = {b}")
    print(f"a == A40 (PR #40 fraction): {a == A40}")
    print(f"b == B40 (PR #40 fraction): {b == B40}")
    assert a == A40 and b == B40
    from decimal import Decimal, getcontext
    getcontext().prec = 40
    print(f"a decimal: {Decimal(a.numerator) / Decimal(a.denominator)}")
    print(f"b decimal: {Decimal(b.numerator) / Decimal(b.denominator)}")
    print(f"float(a) = {float(a)!r}   float(b) = {float(b)!r}")
    print(f"PR40 printed b = 0.6721449458657326 ; "
          f"|float(b) - that| = {abs(float(b) - 0.6721449458657326):.3e} "
          f"(= {abs(float(b) - 0.6721449458657326) / math.ulp(float(b)):.1f} ulp)")
    sig = math.sqrt(float(a) / float(b))
    rho = math.sqrt(2) / sig
    gam = math.sqrt(float(a) * float(b))
    gam0 = 2 * math.sqrt(2) / 3
    print(f"sigma = {sig!r}  rho = {rho!r}  gamma = {gam!r}")
    print(f"gamma - gamma0 = {gam - gam0!r}")
    print(f"sigma*(b - 2 rho/3) = {sig * (float(b) - 2 * rho / 3)!r} ; "
          f"diff vs gamma-gamma0 = "
          f"{sig * (float(b) - 2 * rho / 3) - (gam - gam0):+.3e}")

    # Covering inequalities, exact.
    S = []
    for q in range(n + 1):
        s = F(0)
        for r in range(R):
            inner = sum(p[r][i] * (w[r][q + i] if q + i < n else F(1))
                        for i in range(m))
            s += lam[r] * inner
        S.append(s)
    assert all(s >= 1 for s in S)
    print(f"covering inequalities: {n + 1} ; all >= 1: True")
    print(f"min S_q = {min(S)} at q={S.index(min(S))}")
    least = min((s - 1, q) for q, s in enumerate(S) if s > 1)
    print(f"least positive slack: q={least[1]} value={least[0]}")
    delta = S[0] - 1
    print(f"S_0 - 1 (delta) = {delta} = {float(delta):.6e}")
    print(f"delta == 99750079282427623252/10^32: "
          f"{delta == F(99750079282427623252, 10**32)}")

    # First-cell exact inequalities and endpoint masses.
    cs = []
    for r in range(R):
        assert lam[r] > 0 and p[r][0] > 0 and w[r][0] > 0
        ok = 2 * a * w[r][0] ** 2 > b * m * m * p[r][0] ** 2
        assert ok
        c = sig * float(w[r][0] / (m * p[r][0]))
        cs.append(c)
        print(f"r={r + 1}: 2aw0^2 > b m^2 p0^2: {ok} ; "
              f"c_r = {c!r} ; 2c^2-1 = {2 * c * c - 1:.6f}")
    print(f"c range: [{min(cs)!r}, {max(cs)!r}] ; "
          f"c - 1/sqrt(2) = {cs[0] - 1 / math.sqrt(2)!r}")
    print("ALL EXACT CHECKS PASSED")


if __name__ == "__main__":
    main(sys.argv[1])

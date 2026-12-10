#!/usr/bin/env python3
"""Independent quadrature for HZ-DEFECT-CONSTANT.md (numpy only).

Usage: python3 defect-constant-quad.py <cert_m128_L6_R8.json>

Recomputes, from the pinned certificate's float tables and the
definitions in PR #40 sections 1-2:
  * U(t) by its inclusion-exclusion series, u(t) = (U(t)-U(t-1))/2;
  * the renewal correlation R(d) = (1/2) u(d) + int_0^inf [u(x)u(x+d)-1] dx
    at d = 0.3, 0.7, 0.9, at several mesh sizes (must tend to d/2);
  * g_r = K_r * nu_rho by the antiderivative form, then
        J = sum lambda int (g_r-1)^2,
        E = sum lambda int (g_r-w_r)^2,
        C = sum lambda int g_r (w_r-1),
    with 3-point Gauss-Legendre per breakpoint subinterval (breakpoints
    at i/m and k*rho + i/m), cutoff 12;
  * the cancellation E + 2C = b - 2 rho/3 and
    sigma*(E+2C) = gamma - gamma0.

NOTE on the atom term: in the antiderivative form the U-difference
across the mesh cell containing x already supplies the atom term
(rho/2) K_r(x) -- for the straddling cell, (U(A)-U(B))/2 =
F(A)-F(B) + 1/2 where F(y) = (U(y)-1)/2 is the antiderivative of u.
Adding (rho/2) K_r(x) a second time inflates J and E by ~0.336.
This script does NOT add it; the shipped renewal-gap-replay.cjs
does not either.

Float diagnostics only; the exact claims are in
defect-constant-verify.py. The kernel identity (1) target for J is
1/2 - 2 rho/3 + a rho^2/4.
"""
import json
import math
import sys

import numpy as np

END = 12.0


def U(t):
    """Uniform renewal function: sum_{k<=t} (-1)^k e^{t-k} (t-k)^k / k!."""
    t = np.asarray(t, dtype=float)
    out = np.zeros_like(t)
    pos = t >= 0
    tt = t[pos]
    s = np.zeros_like(tt)
    for k in range(0, int(np.max(tt)) + 1 if tt.size else 0):
        msk = tt >= k
        s[msk] += ((-1) ** k) * np.exp(tt[msk] - k) * (tt[msk] - k) ** k \
            / math.factorial(k)
    out[pos] = s
    return out


def u(t):
    """Continuous density of (1/2) dU: u(t) = (U(t) - U(t-1)) / 2, t > 0."""
    t = np.asarray(t, dtype=float)
    return np.where(t > 0, 0.5 * (U(t) - U(t - 1)), 0.0)


def main(path):
    j = json.load(open(path))
    R, m, L = j["R"], j["m"], j["L"]
    lam = np.array(j["lambda"], dtype=float) / j["lambda_den"]
    P = np.array(j["kernels"], dtype=float) / j["kernel_den"]
    W = np.array(j["weights"], dtype=float) / j["weight_den"]
    a = float(m * np.sum(lam * (P ** 2).sum(axis=1)))
    b = float(1 + 2 / m * np.sum(lam * ((W ** 2).sum(axis=1) - L * m)))
    sig = math.sqrt(a / b)
    rho = math.sqrt(2) / sig
    gam = math.sqrt(a * b)
    print(f"float a={a!r} b={b!r} sigma={sig!r} rho={rho!r} "
          f"gamma={gam!r} gap={gam - 2 * math.sqrt(2) / 3!r}")

    # R(d) convergence study (trapezoid; kinked integrand, O(h)).
    for d in (0.3, 0.7, 0.9):
        row = []
        for h, cut in ((1 / 512, 14), (1 / 2048, 20), (1 / 8192, 20)):
            xs = np.arange(0, cut + 1e-9, h)
            val = 0.5 * u(np.array([d]))[0] + np.trapz(
                u(xs) * u(xs + d) - 1.0, xs)
            row.append(f"h={h:.5f}: {val:.10f} (err {val - d / 2:+.2e})")
        print(f"R({d}) target {d / 2}: " + " ; ".join(row))

    def gvals(x):
        x = np.atleast_1d(np.asarray(x, dtype=float))
        offs = (x[:, None] - np.arange(m + 1)[None, :] / m) / rho
        Um = U(offs.ravel()).reshape(x.shape[0], m + 1)
        D = Um[:, :-1] - Um[:, 1:]
        return (rho / 2) * (m * (D @ P.T))

    pts = {0.0, END}
    for i in range(0, int(END * m) + 1):
        pts.add(i / m)
    k = 0
    while k * rho < END:
        for i in range(m + 1):
            v = k * rho + i / m
            if 0 < v < END:
                pts.add(v)
        k += 1
    pts = np.array(sorted(pts))
    nodes = np.array([-math.sqrt(3 / 5), 0.0, math.sqrt(3 / 5)])
    wts = np.array([5 / 9, 8 / 9, 5 / 9])
    J = E = C = 0.0
    for s in range(len(pts) - 1):
        lo, hi = pts[s], pts[s + 1]
        mid, h = (lo + hi) / 2, (hi - lo) / 2
        xv = mid + h * nodes
        G = gvals(xv)
        wv = np.array([[W[r, min(int(xv[t] * m), L * m - 1)]
                        if xv[t] < L else 1.0
                        for r in range(R)] for t in range(3)])
        J += h * np.sum(wts * np.sum(lam[None, :] * (G - 1) ** 2, axis=1))
        E += h * np.sum(wts * np.sum(lam[None, :] * (G - wv) ** 2, axis=1))
        C += h * np.sum(wts * np.sum(lam[None, :] * G * (wv - 1), axis=1))
    Jt = 0.5 - 2 * rho / 3 + a * rho * rho / 4
    print(f"breakpoints: {len(pts)}")
    print(f"J = {J!r} ; J target (1) = {Jt!r} ; diff {J - Jt:+.3e}")
    print(f"E = {E!r}  (PR40: 0.000015476517909629217)")
    print(f"2 sigma C = {2 * sig * C!r}  (PR40: 0.0000066283016860653)")
    print(f"E+2C = {E + 2 * C!r} ; b-2rho/3 = {b - 2 * rho / 3!r} ; "
          f"diff {E + 2 * C - (b - 2 * rho / 3):+.3e}")
    print(f"sigma*(E+2C) = {sig * (E + 2 * C)!r} ; "
          f"gamma-gamma0 = {gam - 2 * math.sqrt(2) / 3!r} ; "
          f"diff {sig * (E + 2 * C) - (gam - 2 * math.sqrt(2) / 3):+.3e}")


if __name__ == "__main__":
    main(sys.argv[1])

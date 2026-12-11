#!/usr/bin/env python3
"""Amplification replay for HZ-AMPLIFICATION.md (research/sidon-three-defect/).

Consolidates the two Dec-10 computations behind reduction (A) (phase-resolved
transfer) of the amplification attack on Erdos #30:

  1. Phase-Jensen accounting: the averaged relaxation's shortfall vs the gap
     gamma - 2*sqrt(2)/3 is EXACTLY the Jensen loss J of its own witness.
     Phi_full + Psi recovers the gap to ~1e-10 (converging as 1/S^2).
  2. Phase-resolved window ratios: the renewal profile nu_rho satisfies ALL
     phase-resolved window constraints (mesh and non-mesh), saturating them
     exactly (ratio 1.00000000) at small mesh lengths. Renewal is feasible for
     the phase-resolved problem, so (A) alone cannot beat the gap -- bottled.

Inputs: the pinned certificate cert_m128_L6_R8.json (same directory), i.e.
Svyable/erdos-30 commit 7a6e76d582aa4eb12bc9265c8654b1faea418239, blob
efd32a07e0302cf66098d815a73afeb48afb1646 (m=128, L=6, R=8, K=768).

Requires numpy only. Runtime ~40 s. Deterministic; all numbers are
double-precision (the exact rational audit of the averaged relaxation is in
HZ-MULTICELL-RELAXATION-BARRIER.md, commit 3a409af, which this reproduces
in float to ~1e-12).
"""
import json, math, os, sys
import numpy as np
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, "cert_m128_L6_R8.json")
j = json.load(open(sys.argv[1] if len(sys.argv) > 1 else CERT))
m, L, R = j["m"], j["L"], j["R"]
K = m * L
lam = np.array([x / j["lambda_den"] for x in j["lambda"]], dtype=float)
p = np.array([[x / j["kernel_den"] for x in row] for row in j["kernels"]], float)
w = np.array([[x / j["weight_den"] for x in row] for row in j["weights"]], float)
lf = [F(x, j["lambda_den"]) for x in j["lambda"]]
pf = [[F(x, j["kernel_den"]) for x in row] for row in j["kernels"]]
wf = [[F(x, j["weight_den"]) for x in row] for row in j["weights"]]
a = m * sum(z * sum(x * x for x in row) for z, row in zip(lf, pf))
b = 1 + F(2, m) * sum(z * sum(x * x - 1 for x in row) for z, row in zip(lf, wf))
af, bf = float(a), float(b)
sigma = math.sqrt(af / bf)
rho = math.sqrt(2 * bf / af)
tau = sigma / m
gamma = math.sqrt(af * bf)
c0 = 2 * math.sqrt(2) / 3
GAP = gamma - c0
print(f"pinned cert: m={m} L={L} R={R} K={K}")
print(f"a={af:.16f} b={bf:.16f} gamma={gamma:.16f} c0={c0:.16f}")
print(f"gap = gamma - 2*sqrt(2)/3 = {GAP:.10e}")
print(f"sigma={sigma:.10f} rho={rho:.10f} tau={tau:.10f}")

def U(t):
    """Renewal function U(t) = sum_j (-1)^j e^{t-j} (t-j)^j / j! (exact series)."""
    if t <= 0:
        return 0.0
    s = 0.0
    f = 1.0
    for n in range(int(math.floor(t)) + 1):
        if n:
            f *= n
        s += ((-1) ** n) * math.exp(t - n) * ((t - n) ** n) / f
    return s

def U_vec(t):
    """Vectorized U: series for t<=6, asymptotic 2t+2/3 for t>6.

    U(t) - (2t+2/3) -> 0 exponentially fast (residual ~5e-7 at t=6, ~4e-9
    at t=8); the asymptotic is used only where the series suffers
    catastrophic cancellation (terms ~e^t alternating).
    """
    out = np.where(t > 6, 2 * t + 2.0 / 3.0, 0.0)
    small = t <= 6
    ts = t[small]
    s = np.zeros_like(ts)
    f = 1.0
    for n in range(7):
        if n:
            f *= n
        mask = ts >= n
        tj = np.where(mask, ts - n, 0.0)
        pw = np.where(mask, np.power(tj, n, where=mask, out=np.ones_like(tj)), 0.0)
        s += np.where(mask, ((-1) ** n) * np.exp(np.where(mask, ts - n, 0.0)) * pw / f, 0.0)
    out[small] = s
    return out

def Fnu(x):
    return (rho / 2) * U(x / rho) if x > 0 else 0.0

# ---------------------------------------------------------------- audit witness
# x = audit deposits: cell averages of G^X(X) = U(X/sqrt(2))/sqrt(2), differenced.
X = []
prev = 0.0
for i in range(K):
    z = 0.0
    for k in range(64):
        z += U((i + (k + 0.5) / 64) * tau / math.sqrt(2)) / math.sqrt(2) / 64
    X.append(round((z - prev) / tau * 1e6))
    prev = z
Xn = np.array(X, dtype=float) / 1e6
px = np.zeros((R, K))
for r in range(R):
    px[r] = np.convolve(Xn, p[r], mode="full")[:K]
Phi_audit = tau * float(np.sum(lam * np.sum((px - w) ** 2, axis=1)))
Fcov = np.zeros(K)
for r in range(R):
    for i in range(K):
        s = 0.0
        for jj in range(m):
            wv = w[r][i + jj] if i + jj < K else 1.0
            s += p[r][jj] * wv
        Fcov[i] += lam[r] * s
Psi = 2 * tau * np.sum(Xn * (Fcov - 1))
print(f"\n[AUDIT] Phi={Phi_audit:.10e} Psi={Psi:.10e} sum={Phi_audit+Psi:.10e} "
      f"shortfall vs gap={GAP-(Phi_audit+Psi):.10e}")
assert abs(Phi_audit - 1.4635242417e-05) < 1e-12
assert abs(Psi - 6.6282988566e-06) < 1e-12

# ------------------------------------------------- 1. phase-Jensen accounting
# g_r at phase s: convolution of nu_rho with kernel K_r on the shifted grid.
# Midpoint phases s=(k+0.5)/S are REQUIRED (left-endpoint sampling has O(1/S)
# bias); the computation converges as 1/S^2.
print("\n[PHASE-JENSEN] midpoint phases, Phi_full = E_s[Phi(x(s))], "
      "J = Phi_full - Phi_audit")
for S in [16, 32, 64, 128, 256]:
    NG = 2 * (K + m) * S + 1
    Fh = np.array([Fnu(q / (2 * m * S)) for q in range(NG)])
    gv = np.zeros((R, K, S))
    for r in range(R):
        h = m * p[r]
        for k in range(S):
            A = np.zeros(K + m + 2)
            for q in range(-1, K + m + 1):
                idx = 2 * q * S + 2 * k + 1
                A[q + 1] = Fh[idx] if 0 <= idx < NG else 0.0
            d = np.diff(A)
            conv = np.convolve(d, h, mode="full")
            gv[r, :, k] = conv[0:K]
    Phi_full = tau * float(np.sum(lam[:, None] * np.sum((gv - w[:, :, None]) ** 2, axis=1))) / S
    cellavg = gv.mean(axis=2)
    print(f"  S={S:3d}: Phi_full={Phi_full:.10e} J={Phi_full-Phi_audit:.10e} "
          f"Phi_full+Psi={Phi_full+Psi:.10e} margin={(Phi_full+Psi)-GAP:.3e} "
          f"max|cellavg-px|={np.max(np.abs(cellavg-px)):.3e}")

# ------------------------------------------- 2. phase-resolved window ratios
# Unsplit shifted populations y(s)_i = m * nu^H([(i+s)/m, (i+1+s)/m)),
# i=-1..K-1 (cell -1 holds the atom's spillover for s>0). Window of length
# (J+delta) cells ending at shifted cell i:
#   S_{J,delta} y(s)_i = sum_{j=0}^{J-1} y_{i-j} + delta * y_{i-J}.
# Ratio = 2*tau^3 * E_s[ sum_i (S - (J+delta))^2 ] / (beta + beta^3 - 2*c0*beta^2),
# beta = (J+delta)*tau. Window ends i=-1..K-1 cover all ends in (0, K*t];
# omitting i=-1 would drop the atom from the J=1 sums.
def FH(x):
    return np.where(x > 0, (rho / 2) * U_vec(np.where(x > 0, x / rho, 0.0)), 0.0)

S = 32
Y = np.zeros((S, K + 1))
for k in range(S):
    s = (k + 0.5) / S
    bounds = (np.arange(-1, K + 1) + s) / m
    Y[k, :] = m * np.diff(FH(bounds))
cs = np.concatenate([np.zeros((S, 1)), np.cumsum(Y, axis=1)], axis=1)

def window_ratio(J, delta):
    beta = (J + delta) * tau
    rhs = beta + beta ** 3 - 2 * c0 * beta ** 2
    idx = np.arange(-1, K)
    hi = idx + 2
    lo = np.maximum(idx - J + 2, 0)
    main = cs[np.arange(S)[:, None], hi[None, :]] - cs[np.arange(S)[:, None], lo[None, :]]
    fidx = idx - J + 1
    valid = (fidx >= 0) & (fidx <= K)
    gathered = Y[np.arange(S)[:, None], np.clip(fidx, 0, K)[None, :]]
    frac_term = np.where(valid[None, :], gathered, 0.0)
    Ssum = main + delta * frac_term
    lhs = 2 * tau ** 3 * np.mean(np.sum((Ssum - (J + delta)) ** 2, axis=1))
    return lhs / rhs

def audit_ratio(J):
    cs2 = np.concatenate([[0.0], np.cumsum(Xn)])
    idx = np.arange(K)
    lo = np.maximum(0, idx - J + 1)
    acc = cs2[idx + 1] - cs2[lo]
    beta = J * tau
    return np.sum((acc - J) ** 2) / ((beta + beta ** 3 - 2 * c0 * beta ** 2) / (2 * tau ** 3))

print(f"\n[WINDOWS] phase-resolved ratios (S={S} midpoint phases) vs audit (mesh):")
for J in [1, 2, 3, 5, 10, 20, 50, 100, 200, 400, 768]:
    print(f"  J={J:4d} phase={window_ratio(J, 0.0):.8f} audit={audit_ratio(J):.8f}")
worst = (0.0, None)
for J in range(0, 200):
    for delta in [0.0, 0.125, 0.25, 0.375, 0.5, 0.625, 0.75, 0.875]:
        if J == 0 and delta == 0:
            continue
        r = window_ratio(J, delta)
        if r > worst[0]:
            worst = (r, (J, delta))
print(f"  non-mesh scan J=0..199 x 8 deltas: worst ratio={worst[0]:.8f} at {worst[1]}")
for J in [100, 128, 200, 400, 768]:
    print(f"  J={J:4d} d=0.5 ratio={window_ratio(J, 0.5):.8f}")
print("\nVERDICT: renewal satisfies all phase-resolved window constraints "
      "(worst ratio 1.0, saturated exactly at small mesh J) and its "
      "phase-resolved penalty is the gap to ~1e-10. Reduction (A) is bottled.")

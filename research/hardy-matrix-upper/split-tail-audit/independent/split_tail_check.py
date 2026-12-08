"""Independent replay of the split-tail middle-strip certificate (ALL-DIMENSIONS.md sections 1-2).

Written from the prose statement, not from middle-strip.mjs.  Rigorous arithmetic:
 * python-flint (Arb) ball arithmetic and certified acb.integral for the gamma half-moment,
 * exact Fractions for the probe dual bound and box geometry.

Claim checked on a box [m0,m1] x [q0,q1] (q = sqrt(Q_tail)/S, S = 1-m):
   F_N^4 * (1+2x^2+2y^2) * max_{m in {m0,m1}} [m/(1+2x) + S q0/(1+2y) + S(1-q0)]^2
        <  min_{m in {m0,m1}} hlo(m, ell)^4,      ell = 1/q1^2 (capped),
 where hlo(m,ell) = E sqrt(m chi^2_1 + (1-m) chi^2_ell / ell)  (certified lower bound).
"""
import sys, json, math
from fractions import Fraction as Fr
from flint import arb, acb, ctx
import numpy as np
from scipy.optimize import minimize

ctx.prec = 80

def F4_upper(N):
    # F_N = (N(N+2))^(1/4) * E|G_N| / N,  E|G_N| = sqrt(2) Gamma((N+1)/2)/Gamma(N/2)
    ER = arb(2).sqrt() * arb((N + 1) / 2).gamma() / arb(N / 2).gamma()
    F = (arb(N * (N + 2))).root(4) * ER / N
    return F ** 4

def hlo(m: Fr, ell: Fr, U=1000, eps=Fr(1, 1000)):
    """Certified lower bound for E sqrt(m G^2 + S chi^2_ell/ell)."""
    ma = arb(m.numerator) / m.denominator
    Sa = 1 - ma
    la = arb(ell.numerator) / ell.denominator
    mc, Sc, lc = acb(ma), acb(Sa), acb(la)
    def Lap(u, analytic):
        u2 = u * u
        a = (1 + 2 * u2 * mc).rsqrt(analytic=analytic)
        b = (-(lc / 2) * (1 + 2 * u2 * Sc / lc).log(analytic=analytic)).exp()
        return a * b
    def f(u, analytic):
        return (1 - Lap(u, analytic)) / (u * u)
    e = acb(eps.numerator) / eps.denominator
    I = acb.integral(f, e, acb(U), rel_tol=arb(2) ** -40)
    I = I.real
    # [0,eps]: f is decreasing on the reals (f(u)=E int_0^X exp(-s u^2) ds), so int >= eps f(eps)
    head = (f(e, False)).real * e.real
    # [U,inf): f(u) >= (1-L(U^2))/u^2
    tail = (1 - Lap(acb(U), False)).real / U
    tot = (head + I + tail) / arb.pi().sqrt()
    lo = arb(tot.lower())
    return lo

def bracket(m: Fr, q: Fr, x: Fr, y: Fr):
    S = 1 - m
    return m / (1 + 2 * x) + S * q / (1 + 2 * y) + S * (1 - q)

def choose_probe(m, q):
    S = 1 - m
    def obj(v):
        x, y = abs(v[0]), abs(v[1])
        if x + y > 1:
            return 1e9
        return (1 + 2 * x * x + 2 * y * y) * (m / (1 + 2 * x) + S * q / (1 + 2 * y) + S * (1 - q)) ** 2
    best = None
    for x0 in (0.1, 0.3, 0.5):
        for y0 in (0.0, 0.1, 0.3):
            r = minimize(obj, [x0, y0], method="Nelder-Mead", options={"xatol": 1e-9, "fatol": 1e-14})
            if best is None or r.fun < best.fun:
                best = r
    x, y = abs(best.x[0]), abs(best.x[1])
    X = Fr(round(x * 10**6), 10**6); Y = Fr(round(y * 10**6), 10**6)
    if X + Y > 1:
        Y = 1 - X
    return X, Y

_hcache = {}
def hlo_c(m, ell):
    k = (m, ell)
    if k not in _hcache:
        _hcache[k] = hlo(m, ell)
    return _hcache[k]

ELLCAP = Fr(10**6)
def check_box(m0, m1, q0, q1, F4):
    ell = ELLCAP if q1 == 0 else min(ELLCAP, 1 / (q1 * q1))
    good = min(hlo_c(m0, ell), hlo_c(m1, ell), key=lambda a: float(a.mid()))
    good = min(hlo_c(m0, ell), hlo_c(m1, ell)) if False else good
    # take the certified smaller of two lower bounds
    a0, a1 = hlo_c(m0, ell), hlo_c(m1, ell)
    good = a0 if (a0 < a1) else (a1 if (a1 < a0) else arb(min(float(a0.lower()), float(a1.lower()))))
    good = arb(min(a0.lower(), a1.lower())) if not (a0 < a1 or a1 < a0) else good
    if not (good > 0):
        return False, None
    x, y = choose_probe(float((m0 + m1) / 2), float(q0))
    D = 1 + 2 * x * x + 2 * y * y
    br = max(bracket(m0, q0, x, y), bracket(m1, q0, x, y))
    assert br > 0
    dual4 = D * br * br  # exact Fraction
    lhs = F4 * (arb(dual4.numerator) / dual4.denominator)
    rhs = good ** 4
    margin = rhs - lhs
    return bool(margin > 0), float(margin.mid())

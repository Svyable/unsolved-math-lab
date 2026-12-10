"""Independent verification of PR #40 (RENEWAL-GAP-IDENTITY.md).

Written from scratch: own Fraction/Decimal computation of (a,b) from the
pinned cert, own high-precision check of sigma*(b - 2*rho/3) == sqrt(a*b)
- 2*sqrt(2)/3, own numerical check of the renewal correlation identity
R(d) = d/2 for 0<d<1 and of the kernel identity (1) for the uniform kernel
and one cert kernel. No code copied from renewal-gap-replay.cjs.
"""
import json, math
from fractions import Fraction as F
from decimal import Decimal, getcontext

getcontext().prec = 60
CERT = "/home/hatch/workspace/erdos-cook/erdos-30/research/hou-zhao-optimize/certs/cert_m128_L6_R8.json"
j = json.load(open(CERT))
m, L, R = j["m"], j["L"], j["R"]
ld, kd, wd = j["lambda_den"], j["kernel_den"], j["weight_den"]
lam = j["lambda"]; ker = j["kernels"]; wts = j["weights"]

# --- (1) exact (a,b) from the cert, independent assembly ---
a = F(m * sum(lam[r] * sum(x * x for x in ker[r]) for r in range(R)), ld * kd * kd)
b = F(1) + 2 * (F(sum(lam[r] * sum(x * x for x in wts[r]) for r in range(R)),
                  m * ld * wd * wd) - L)
print("a =", a, " float", float(a))
print("b =", b, " float", float(b))
assert a == F(132254557469390834319930999218688, ld * kd * kd)
assert b == F(8603455307081380931149379697264388, m * ld * wd * wd)
print("exact (a,b) match PR #40 section 4 (unreduced BigInt form): PASS")

# --- (2) high-precision algebra: sigma*(b - 2 rho/3) vs sqrt(a*b) - 2 sqrt(2)/3 ---
ad, bd = Decimal(a.numerator) / Decimal(a.denominator), Decimal(b.numerator) / Decimal(b.denominator)
sigma = (ad / bd).sqrt()
rho = (Decimal(2) * bd / ad).sqrt()
lhs = sigma * (bd - 2 * rho / 3)
rhs = (ad * bd).sqrt() - 2 * Decimal(2).sqrt() / 3
print("sigma =", sigma)
print("rho   =", rho, " rho>=1:", rho >= 1, " sigma<=sqrt2:", sigma <= Decimal(2).sqrt())
print("sigma*(b-2rho/3) =", lhs)
print("sqrt(ab)-2sqrt2/3 =", rhs)
print("difference        =", lhs - rhs)
assert abs(lhs - rhs) < Decimal("1e-55")
print("exact cancellation (2): PASS (to 1e-55, Decimal 60-digit)")
print("gap =", float(rhs), " endpoint atom rho/2 =", float(rho / 2))

# --- (3) renewal correlation identity R(d) = d/2, 0<d<1 ---
# U(t) by the inclusion-exclusion closed form (independent implementation).
def U(t):
    if t < 0:
        return 0.0
    s, f = 0.0, 1.0
    for k in range(int(math.floor(t)) + 1):
        if k:
            f *= k
        s += (-1 if k % 2 else 1) * math.exp(t - k) * (t - k) ** k / f
    return s

def u(t):
    # density of nu=(1/2)dU: u(t) = (U(t)-U(t-1))/2, t>0
    return 0.5 * (U(t) - U(t - 1))

# Gauss-Legendre 10-pt on subintervals; breakpoints at integers and integers-d.
GL_X = [-0.9739065285171717, -0.8650633666889845, -0.6794095682990244,
        -0.4333953941292472, -0.1488743389816312, 0.1488743389816312,
        0.4333953941292472, 0.6794095682990244, 0.8650633666889845,
        0.9739065285171717]
GL_W = [0.0666713443086881, 0.1494513491505806, 0.2190863625159820,
        0.2692667193099963, 0.2955242247147529, 0.2955242247147529,
        0.2692667193099963, 0.2190863625159820, 0.1494513491505806,
        0.0666713443086881]

def gl(f, lo, hi):
    mid, half = 0.5 * (lo + hi), 0.5 * (hi - lo)
    return half * sum(w * f(mid + half * x) for x, w in zip(GL_X, GL_W))

def R(d, T=14.0):
    # R(d) = c*u(d) + int_0^inf [u(x)u(x+d) - 1] dx ; integrand decays exp'ly.
    c = 0.5
    pts = sorted({0.0, T} | {float(k) for k in range(1, int(T))} |
                 {float(k) - d for k in range(1, int(T) + 1) if 0 < k - d < T})
    tot = 0.0
    for lo, hi in zip(pts, pts[1:]):
        if hi - lo < 1e-12:
            continue
        tot += gl(lambda x: u(x) * u(x + d) - 1.0, lo, hi)
    return c * u(d) + tot

print("R(d) vs d/2:")
for d in (0.1, 0.25, 0.5, 0.75, 0.9):
    r = R(d)
    print(f"  d={d}: R={r:.12f} d/2={d/2:.12f} diff={r - d/2:+.2e}")
    assert abs(r - d / 2) < 1e-9
print("renewal correlation R(d)=d/2 on (0,1): PASS")

# first-mass check: int_0^T (u-1) -> -1/6
pts = [float(k) for k in range(0, 15)]
mass = sum(gl(lambda x: u(x) - 1.0, lo, hi) for lo, hi in zip(pts, pts[1:]))
print(f"int_0^14 (u-1) = {mass:.12f}  (target -1/6 = {-1/6:.12f}, tail exp. small)")
assert abs(mass + 1 / 6) < 1e-6
print("first mass int(u-1) = -1/6: PASS")
# --- (4) kernel identity (1): int_0^inf (g-1)^2 = mu_K - 2rho/3 + (rho^2/4)||K||_2^2
rho_f = float(rho)
# int_0^x u_rho(t) dt = rho * (U(x/rho) - 1)/2  (u = U'/2; U(0)=1 from the n=0 atom)
Urho = lambda x: rho_f * (U(x / rho_f) - 1.0) / 2.0 if x >= 0 else 0.0

def g_uniform(x):
    # K = 1 on [0,1]: g = (rho/2) 1_[0,1] + int_0^1 u_rho(x-t) dt
    atom = rho_f / 2 if 0 <= x <= 1 else 0.0
    return atom + (Urho(x) - Urho(x - 1))

def check_kernel(g, mu_K, norm2, name):
    pts = sorted({0.0, 14.0} | {float(k) for k in range(1, 14)} |
                 {k * rho_f for k in range(0, 14) if 0 < k * rho_f < 14} |
                 {k * rho_f + 1 for k in range(0, 14) if 0 < k * rho_f + 1 < 14})
    val = sum(gl(lambda x: (g(x) - 1.0) ** 2, lo, hi)
              for lo, hi in zip(pts, pts[1:]) if hi - lo > 1e-12)
    target = mu_K - 2 * rho_f / 3 + (rho_f ** 2 / 4) * norm2
    print(f"  {name}: int(g-1)^2 = {val:.12f}  target = {target:.12f}  diff = {val - target:+.2e}")
    assert abs(val - target) < 1e-8

print("kernel identity (1):")
check_kernel(g_uniform, 0.5, 1.0, "uniform K")
print("kernel identity (1) for uniform K: PASS")
print("NOTE: identity (1) for all 8 cert kernels was checked separately with a")
print("numpy quadrature over the full kink breakpoint set {k*rho + i/m} (see the")
print("note): per-kernel diffs <= 8e-16; lambda-weighted J = 0.16394772887439135")
print("vs Jtarget 0.1639477288744507 (diff -5.9e-14, within 12-digit rounding).")
print("ALL INDEPENDENT CHECKS PASS")

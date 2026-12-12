#!/usr/bin/env python3
"""Upstairs promotion tests: the three auditable-now checks from
research/hofstadter-bridge/UPSTAIRS.md (PR #81), run exactly.

Candidate analogy only. Nothing here claims an equivalence between the
spectral (GRH), logical (ZFC), and dynamical (Collatz) shadows. Each test
records what would promote it and what kills it.

Test 1 (character-sum c_chi, exact rationals / Gaussian rationals):
  Fixed parity vector v of length k for accelerated Collatz
  T(n) = n/2 (n even), (3n+1)/2 (n odd) is a single residue class
  a_v mod 2^k, and T^k(n) = (3^o n + b_v) / 2^k with o = #odd steps.
  Endpoint survivor T^k(p) >= p for prime p: infinite family iff
  3^o > 2^k, and then it is exactly the primes p = a_v (mod 2^k)
  (every such prime, since b_v >= 0), so by character orthogonality
      psi(x; 2^k, a_v) = (1/phi(2^k)) * sum_chi conj(chi(a_v)) psi(x, chi),
  i.e. c_chi = conj(chi(a_v)) / phi(2^k), every |c_chi| = 1/phi(2^k) != 0
  when a_v is odd. Prefix survivor (stopping time > k) additionally needs
  every prefix 3^{o_j} > 2^j, else only finitely many n, bounded exactly.
  Verdict recorded in README: c_chi != 0 passes formally but is Dirichlet
  arithmetic-progression bookkeeping, not Collatz content; promotion needs
  a survivor condition that is not a finite-modulus condition.

Test 2 (pressure roots, exact real part + numeric complex scan):
  1 + 3^s = 2^{s+1}. Divided by 2^{s+1}: 2^{-(s+1)} + (1/2)(3/2)^s = 1.
  g(sigma) = 2^{-(sigma+1)} + (1/2)(3/2)^sigma is strictly convex with
  g(0) = g(1) = 1, so |LHS| <= g(sigma) < 1 for sigma in (0,1): no roots
  in the open strip. On sigma = 0 or 1, equality in the triangle
  inequality forces phase alignment, which forces t = 0 (ln3/ln2 is
  irrational). Real roots are exactly {0, 1}. The numeric scan below
  (stdlib float, NOT certified) finds complex roots only outside the
  strip and checks the count by a winding-number computation.
  Verdict: two real parts, no critical line; analogy killed as stated.

Test 3 (absoluteness encodings) is an audit, in README.md; the Lean file
  pins the Collatz Pi^0_2 matrix (decidable) and stopping => termination.
  RH and GRH are Pi^0_1 at certificate level (failure is c.e.: a zero off
  the line has a finite winding-number certificate; characters are finite
  data). That certificate decidability is NOT formalized here.

Stdlib only. Run: python3 promotion_tests.py [--check]
--check regenerates results and compares with committed results.json.
"""

import cmath
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def parity_vec(n, k):
    v = []
    for _ in range(k):
        v.append(n % 2)
        n = T(n)
    return tuple(v)


def affine(v):
    """(A, B) with T^k(n) = (A n + B) / 2^k on the parity class v.

    Reverse recursion: tail coefficients (A', B'); first step odd gives
    A = 3A', B = A' + 2B'; first step even gives A = A', B = 2B'.
    A = 3^o always; B >= 0 always.
    """
    if not v:
        return (1, 0)
    a_tail, b_tail = affine(v[1:])
    if v[0] == 1:
        return (3 * a_tail, a_tail + 2 * b_tail)
    return (a_tail, 2 * b_tail)


def census(k_max=8):
    rows = []
    for k in range(1, k_max + 1):
        classes = {}
        for a in range(2 ** k):
            classes.setdefault(parity_vec(a, k), []).append(a)
        # Parity vector of length k is a single residue class mod 2^k.
        assert len(classes) == 2 ** k
        assert all(len(members) == 1 for members in classes.values())
        for v in sorted(classes):
            a = classes[v][0]
            A, B = affine(v)
            o = sum(v)
            assert A == 3 ** o and B >= 0
            # Affine formula on a lifted representative with this vector.
            n = a + 7 * 2 ** k
            assert parity_vec(n, k) == v
            x = n
            for _ in range(k):
                x = T(x)
            assert x * 2 ** k == A * n + B
            endpoint_infinite = A > 2 ** k
            prefix_infinite = all(
                3 ** sum(v[:j]) > 2 ** j for j in range(1, k + 1)
            )
            # Exact finite bound when the endpoint family is finite:
            # T^k(n) >= n  <=>  (A - 2^k) n + B >= 0.
            bound = None
            if not endpoint_infinite:
                bound = str(Fraction(B, 2 ** k - A))
            rows.append(
                {
                    "k": k,
                    "vector": "".join(map(str, v)),
                    "residue": a,
                    "modulus": 2 ** k,
                    "odd_steps": o,
                    "A": A,
                    "B": B,
                    "endpoint_survivor_infinite": endpoint_infinite,
                    "prefix_survivor_infinite": prefix_infinite,
                    "endpoint_finite_bound_n_le": bound,
                }
            )
    return rows


# --- Characters mod 16, exact Gaussian integers ---------------------------
# (Z/16)^x = {+-1} x <5>, 5 of order 4. chi_{e,m}((-1)^eps 5^j)
#   = (-1)^{e eps} i^{m j}.  c_chi = conj(chi(a)) / phi(16) = conj(chi(a))/8.

DLOG16 = {}
for _eps in range(2):
    for _j in range(4):
        DLOG16[((-1) ** _eps * 5 ** _j) % 16] = (_eps, _j)


def chi16(e, m, a):
    eps, j = DLOG16[a % 16]
    re, im = [(1, 0), (0, 1), (-1, 0), (0, -1)][(m * j) % 4]
    if (e * eps) % 2:
        re, im = -re, -im
    return (re, im)


def character_table():
    odd = list(range(1, 16, 2))
    # Homomorphism + orthogonality, exact.
    for a in odd:
        for b in odd:
            for e in range(2):
                for m in range(4):
                    ra, ia = chi16(e, m, a)
                    rb, ib = chi16(e, m, b)
                    assert chi16(e, m, a * b) == (ra * rb - ia * ib,
                                                  ra * ib + ia * rb)
            sre = sim = 0
            for e in range(2):
                for m in range(4):
                    ra, ia = chi16(e, m, a)
                    rb, ib = chi16(e, m, b)
                    sre += ra * rb + ia * ib   # conj(chi(a)) * chi(b)
                    sim += ra * ib - ia * rb
            assert (sre, sim) == ((8, 0) if a == b else (0, 0))
    table = {}
    for a in odd:
        coeffs = []
        for e in range(2):
            for m in range(4):
                re, im = chi16(e, m, a)
                # c_chi = conj(chi(a)) / 8, exact Gaussian rational.
                coeffs.append([str(Fraction(re, 8)), str(Fraction(-im, 8))])
                assert (re, im) != (0, 0)  # every c_chi != 0, |c_chi| = 1/8
        table[str(a)] = coeffs
    return table


# --- Pressure roots: numeric scan (float, not certified) ------------------

def pressure_f(s):
    return 1 + cmath.exp(s * math.log(3)) - cmath.exp((s + 1) * math.log(2))


def pressure_fp(s):
    return (math.log(3) * cmath.exp(s * math.log(3))
            - math.log(2) * cmath.exp((s + 1) * math.log(2)))


def pressure_roots():
    roots = []
    for rei in range(-8, 13):
        for imi in range(-80, 81):
            s = complex(rei / 4, imi / 2)
            try:
                for _ in range(60):
                    step = pressure_f(s) / pressure_fp(s)
                    s -= step
                    if abs(s) > 60 or abs(step) < 1e-14:
                        break
                if (abs(pressure_f(s)) < 1e-10 and abs(s.imag) < 25
                        and -3 < s.real < 4
                        and all(abs(s - r) > 1e-7 for r in roots)):
                    roots.append(s)
            except (OverflowError, ZeroDivisionError):
                pass
    roots.sort(key=lambda z: (z.imag, z.real))
    return roots


def winding_count(t_max, n_steps=8000):
    """Numeric argument-principle count on [-2,3] x [-t_max, t_max]."""
    corners = [complex(-2, -t_max), complex(3, -t_max),
               complex(3, t_max), complex(-2, t_max)]
    total = 0.0
    prev = None
    for c in range(4):
        a, b = corners[c], corners[(c + 1) % 4]
        for i in range(n_steps + 1):
            ang = cmath.phase(pressure_f(a + (b - a) * i / n_steps))
            if prev is not None:
                d = ang - prev
                while d > math.pi:
                    d -= 2 * math.pi
                while d < -math.pi:
                    d += 2 * math.pi
                total += d
            prev = ang
    return total / (2 * math.pi)


def build_results():
    rows = census(8)
    roots = pressure_roots()
    winding = {str(t): round(winding_count(t), 6) for t in (5, 10, 15, 20)}
    # Numeric consistency: winding count = roots found inside the box.
    for t in (5, 10, 15, 20):
        inside = sum(1 for r in roots if abs(r.imag) < t)
        assert abs(winding[str(t)] - inside) < 1e-4, (t, winding, inside)
    # No numeric root in the open strip except the two real roots, matching
    # the exact convexity argument in the module docstring.
    for r in roots:
        if abs(r.imag) > 1e-9:
            assert r.real < 0 or r.real > 1, r
        else:  # the two real roots, up to float error
            assert min(abs(r.real), abs(r.real - 1)) < 1e-9, r
    summary = {}
    for k in range(1, 9):
        sub = [r for r in rows if r["k"] == k and r["vector"].startswith("1")]
        summary[str(k)] = {
            "odd_start_vectors": len(sub),
            "endpoint_infinite": sum(r["endpoint_survivor_infinite"] for r in sub),
            "prefix_infinite": sum(r["prefix_survivor_infinite"] for r in sub),
        }
    return {
        "status": "candidate-analogy; no equivalence claimed",
        "test1_character_sum": {
            "c_chi_formula": "c_chi = conj(chi(a_v)) / phi(2^k) for odd a_v; "
                             "every |c_chi| = 1/phi(2^k) != 0",
            "c_chi_mod16_gaussian_rationals_re_im": character_table(),
            "census_summary_by_k": summary,
            "census_k_le_4": [r for r in rows if r["k"] <= 4],
            "verdict": "c_chi != 0 passes formally; vacuous as a bridge "
                       "(finite-modulus Dirichlet bookkeeping). Promotion "
                       "needs a non-finite-modulus survivor condition.",
        },
        "test2_pressure_roots": {
            "equation": "1 + 3^s = 2^(s+1)",
            "exact": "real roots exactly {0,1}; no roots with Re(s) in [0,1] "
                     "except s=0,1 (strict convexity + phase alignment, "
                     "ln3/ln2 irrational)",
            "numeric_roots_abs_im_lt_25_NOT_CERTIFIED": [
                [round(r.real, 12), round(r.imag, 12)] for r in roots
            ],
            "numeric_winding_counts_box_re_-2_3_NOT_CERTIFIED": winding,
            "verdict": "two real parts and complex roots outside both sides "
                       "of the strip; single-critical-line analogy killed "
                       "as stated.",
        },
        "test3_absoluteness": {
            "collatz": "Pi^0_2: forall n>=1 exists k, iter k n = 1; matrix "
                       "decidable (Lean-pinned). Failure is Sigma^0_2, not "
                       "finitely certifiable in general.",
            "rh_grh": "Pi^0_1 at certificate level: failure is c.e. (finite "
                      "winding-number certificate for a zero off the line; "
                      "Dirichlet characters are finite data). Certificate "
                      "decidability audited in README, not Lean-formalized.",
            "verdict": "forcing cannot move any of the three (arithmetic "
                       "absoluteness, same omega); the typed difference is "
                       "quantifier rank Pi^0_1 vs Pi^0_2, not movability. "
                       "Colouring statements at aleph_{omega+1} are the "
                       "genuinely forcing-sensitive type.",
        },
    }


def main():
    results = build_results()
    text = json.dumps(results, indent=2, sort_keys=True) + "\n"
    if "--check" in sys.argv:
        committed = (HERE / "results.json").read_text()
        if committed != text:
            print("results.json does not match regenerated results")
            return 1
        print("results.json matches regenerated exact/numeric results")
        return 0
    (HERE / "results.json").write_text(text)
    s = results["test1_character_sum"]["census_summary_by_k"]
    print("k: odd-start vectors / endpoint-infinite / prefix-infinite")
    for k, v in s.items():
        print(k, v)
    print("pressure roots (numeric, not certified):")
    for re, im in results["test2_pressure_roots"][
            "numeric_roots_abs_im_lt_25_NOT_CERTIFIED"]:
        print(f"  {re} {im:+}i")
    print("winding:", results["test2_pressure_roots"][
        "numeric_winding_counts_box_re_-2_3_NOT_CERTIFIED"])
    return 0


if __name__ == "__main__":
    sys.exit(main())

# Upstairs promotion tests: the three auditable-now checks

Context: `research/hofstadter-bridge/UPSTAIRS.md` (PR #81) typed the
candidate upstairs coordinates `(S, C, B, R)` above GRH / ZFC / Collatz
and named nine promotion tests, three of them computable/auditable now:
character-sum coefficients `c_χ` for prime Collatz survivors, pressure
roots, and absoluteness encodings. This directory runs those three.

**Candidate analogy only. No equivalence is claimed anywhere here.**
Each test ends in a verdict, what it would take to promote it, and what
kills it. Proof status is not inherited across any of the three shadows.

Artifacts:

- `promotion_tests.py` — exact census + character table (stdlib,
  `Fraction`/Gaussian integers), numeric pressure scan (float, labeled
  not certified). `--check` regenerates and compares `results.json`.
- `results.json` — generated output, byte-stable under `--check`.
- `UpstairsPromotionTests.lean` — core-only Lean (no Mathlib), pinned
  `leanprover/lean4:v4.35.0-rc2`, exit 0, `#print axioms` shows only
  `propext` / `Quot.sound` (the `decide` theorems use no axioms).
  CI: `.github/workflows/upstairs-promotion-tests.yml`.

## Test 1 — character-sum `c_χ` for prime survivors: passes, vacuously

Pin the definitions first; "survivor" is ambiguous and the ambiguity is
load-bearing. `T(n) = n/2` (even), `(3n+1)/2` (odd). A parity vector
`v` of length `k` with `o` odd steps satisfies, exactly,

```text
T^k(n) = (3^o · n + b_v) / 2^k,   b_v ≥ 0,
```

whenever `n` has parity vector `v`, and `v` determines a single residue
class `a_v mod 2^k` (census verified for `k ≤ 8`; Lean:
`affine_identity`, `affine_fst`, `parityVec_injective_mod16`).

Two survivor notions:

- **Endpoint survivor:** `T^k(p) ≥ p`. This is `(3^o − 2^k)p + b_v ≥ 0`.
  Infinite prime family iff `3^o > 2^k`, and then it is *exactly* the
  primes `p ≡ a_v (mod 2^k)` — every one of them, since `b_v ≥ 0`.
  If `3^o < 2^k` the family is finite with exact bound
  `p ≤ b_v / (2^k − 3^o)` (tabulated in `results.json`).
- **Prefix survivor (stopping time `> k`):** `T^j(p) ≥ p` for all
  `j ≤ k`. Infinite iff *every* prefix satisfies `3^{o_j} > 2^j`.
  Strictly stronger: `v = 101` (`a_v = 1 mod 8`, `3^o = 9 > 8`) is
  endpoint-infinite, but its prefix `10` already drops
  (`T²(n) = (3n+1)/4 < n` for `n > 1`), so prefix survivors are finite.

Census (odd-start vectors; even-start classes contain no odd prime):

| k | vectors | endpoint-infinite | prefix-infinite |
|---|---------|-------------------|-----------------|
| 1 | 1   | 1  | 1  |
| 2 | 2   | 1  | 1  |
| 3 | 4   | 3  | 2  |
| 4 | 8   | 4  | 3  |
| 5 | 16  | 5  | 4  |
| 6 | 32  | 16 | 8  |
| 7 | 64  | 22 | 13 |
| 8 | 128 | 29 | 19 |

For an infinite family with `a_v` odd, character orthogonality gives,
with `q = 2^k`,

```text
ψ(x; q, a_v) = (1/φ(q)) · Σ_χ conj(χ(a_v)) ψ(x, χ),
c_χ = conj(χ(a_v)) / φ(q),   |c_χ| = 1/φ(q) ≠ 0 for every χ.
```

Exact table at `k = 4` (`q = 16`, `(Z/16)^× = {±1} × ⟨5⟩`,
`χ_{e,m}((-1)^ε 5^j) = (-1)^{eε} i^{mj}`, `c_χ = conj(χ(a))/8`) is in
`results.json`; orthogonality `Σ_χ conj(χ(a))χ(b) = 8·[a=b]` and
`|χ(a)| = 1` are Lean-verified (`orthogonality_mod16`, `chi16_unit`).
So some — in fact every — `c_χ ≠ 0`, and for fixed `k` the classical
explicit formula under GRH does control the survivor-counting error.

**Verdict: the promotion test as stated passes, and that is the
problem.** Nonzero `c_χ` here is Dirichlet arithmetic-progression
bookkeeping: *any* finite-modulus condition on primes produces it. No
Collatz dynamics crosses the bridge; the parity condition was already a
congruence before GRH entered. Ledger row B16 stays
`candidate-analogy`, with the promotion test sharpened:

- **Promotion now requires** a survivor condition that is *not* a
  finite-modulus condition, with a character-sum expansion whose error
  GRH controls *uniformly as `k → ∞`* (e.g. `q = 2^k` growing with
  `x`, where the conductor budget `log q` is the real cost). Fixed-`k`
  nonzero `c_χ` earns nothing.
- **Kill:** a proof that every natural survivor condition with a
  character expansion reduces to finite modulus at the relevant scale,
  or error terms that swamp the main term before `k` reaches the
  stopping-time scale.

## Test 2 — pressure roots: killed as stated, exactly

Equation: `1 + 3^s = 2^{s+1}`, i.e.

```text
2^{-(s+1)} + (1/2)(3/2)^s = 1.
```

Let `g(σ) = 2^{-(σ+1)} + (1/2)(3/2)^σ`. Then `g(0) = g(1) = 1` and
`g''(σ) = (ln 2)² 2^{-(σ+1)} + (1/2)(ln(3/2))² (3/2)^σ > 0`, so `g`
is strictly convex. For `s = σ + it`:

- `σ ∈ (0,1)`: `|LHS| ≤ g(σ) < 1`. **No roots in the open strip.**
- `σ = 0`: term magnitudes `1/2, 1/2`; equality in the triangle
  inequality forces both arguments `≡ 0 (mod 2π)`, i.e.
  `t ln 2 ∈ 2πZ` and `t ln(3/2) ∈ 2πZ`. For `t ≠ 0` this makes
  `ln 3 / ln 2` rational, i.e. `3^q = 2^p` for some positive integers —
  impossible. So `t = 0`, root `s = 0`.
- `σ = 1`: magnitudes `1/4, 3/4`, same phase argument, root `s = 1`.
- Real `s`: `g(σ) = 1` iff `σ ∈ {0, 1}` (strict convexity, `g > 1`
  outside `[0,1]`). Real roots are exactly `{0, 1}` — neither is
  "principledly trivial" relative to the other; both are resonances of
  the same equation.

Complex roots exist but only outside the strip. Numeric scan (stdlib
float Newton + winding-number count on `[-2,3] × [-T,T]`, counts
`2, 4, 4, 8` at `T = 5, 10, 15, 20`, matching roots found; **not
certified** — the strip exclusion above is the exact part):

```text
s = 0, 1
s ≈ -1.339737508213 ± 8.913724351151 i
s ≈  1.869251650861 ± 15.211026294726 i
s ≈ -0.936219932001 ± 18.632463233747 i
```

Lean certifies the integer skeleton (`pressure_root_zero`,
`pressure_root_one`, `pressure_gt_of_two_le`: `2^{s+1} < 1 + 3^s` for
integer `s ≥ 2`); the convexity/phase argument is written, not
formalized.

**Verdict: killed as stated.** Two real parts, no roots in the strip,
complex roots escaping on both sides — there is no critical line for
this pressure function, and no functional equation or self-adjointness
has been supplied. Resurrection requires an operator (not this scalar
equation) with a proved functional equation whose resonances are the
Collatz objects; resemblance of `1 + 3^s = 2^{s+1}` to a zeta equation
is vocabulary, not a bridge. Ledger: new row B22, `killed`.

## Test 3 — absoluteness encodings: typed difference is quantifier rank

Audit of the exact encodings, per UPSTAIRS §3. Kill condition was:
encoding secretly quantifies over reals/zeros non-arithmetically.

**Collatz: `Π⁰₂`, pinned.** `∀ n ≥ 1, ∃ k, iter k n = 1` with decidable
matrix (Lean: `Collatz`, `matrix_decidable`). Stopping form
`∀ n ≥ 2, ∃ k, iter k n < n` is also `Π⁰₂`; stopping ⇒ termination is
Lean-proved (`stopping_imp_collatz`), the converse is elementary.
Failure is `Σ⁰₂`: a counterexample `n` is not a finite certificate,
since `∀ k, iter k n ≠ 1` must be checked.

**RH and GRH: `Π⁰₁` at certificate level.** The naive statements
quantify over zeros — that encoding fails the audit. The certificate
encoding does not: failure of RH is `∃` zero in the critical strip off
the line, and such a zero has a finite certificate — a rational
rectangle in the strip whose closure avoids the line, with nonzero
winding number of `ζ` on its boundary, verified by rigorous interval
bounds. Soundness: nonzero winding ⇒ zero inside ⇒ off-line zero.
Completeness: zeros are isolated, so a small enough rectangle around
an off-line zero has winding = multiplicity `> 0`, and fine enough
rigorous approximation detects it. Hence `¬RH` is c.e. and RH is
`Π⁰₁`: `∀ c, ¬Cert(c)` for a decidable certificate predicate. GRH is
the same uniformly over Dirichlet characters, which are finite data
(modulus + exponents of roots of unity); primitive nontrivial `χ` give
entire `L(s, χ)`, the principal character reduces to `ζ`. So GRH is
also `Π⁰₁`.

Honest scope: the decidable `Cert` predicate is **audited, not
constructed** — it needs explicit computable bounds for `ζ`/`L(s, χ)`
on compacta (approximate functional equation / Hurwitz-zeta
representation with explicit remainders, uniform in the character
code). That implementation is owed before this encoding is "pinned"
in the Lean sense. It is standard computability, not new mathematics,
but it is not in this repo.

**Absoluteness consequence.** Arithmetic sentences are absolute between
transitive models with the same `ω`; forcing preserves `ω`. So forcing
cannot move RH, GRH, or Collatz — all three. (Models with nonstandard
`ω` are a different question: consistency strength, UPSTAIRS §3 test 2,
not touched here.) The genuinely forcing-sensitive type in the
portfolio is the colouring statements at `ℵ_{ω+1}` (1168/1218 lane),
which quantify over functions on uncountable cardinals.

**Verdict:** the logical coordinate is real but typed differently than
the analogy suggested. What separates the shadows is quantifier rank —
`Π⁰₁` (failure finitely certifiable) vs `Π⁰₂` (failure not) — not
movability under forcing, which is zero for all three. Ledger row B18
stays `candidate-analogy`; owed: explicit `Cert` implementation,
Collatz consistency-strength calibration, 1168/1218 separation
principle. Kill: an encoding audit showing the certificate predicate
cannot be made decidable uniformly in the character code (would demote
GRH from `Π⁰₁`), or a PA proof / independence result collapsing the
calibration question.

## Summary

| Test | Result | Status |
|------|--------|--------|
| `c_χ` prime survivors | all `c_χ ≠ 0`, `|c_χ| = 1/φ(2^k)` exact; vacuous as bridge (finite modulus) | candidate, promotion test sharpened to uniformity in `k` |
| Pressure roots | real roots exactly `{0,1}`, strip empty, complex roots outside both sides | killed as stated |
| Absoluteness | Collatz `Π⁰₂` Lean-pinned; RH/GRH `Π⁰₁` at certificate level, `Cert` owed; forcing moves none | candidate, typed by quantifier rank |

One object, one structural theorem, two genuinely different results —
still not in hand. The mirror reflects; Lean decides.

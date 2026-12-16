# Erdős #241 — Green B3 bound: independent certification of the γ(p) > 1/7 piece

**Label: PURE (Lean-certified analytic core piece) + conditional interface.
NOT a complete B3 upper bound. NOT claimed as unclaimed territory.**

Duplicate-check note (Dec 12, 2026): `nil-commits/Arithmetica4` (Apache-2.0)
claims a B3 upper bound `((699/200)^(1/3)+ε) N^(1/3)`, beating Green, with
0 sorry claimed; **not independently verified by us**. This piece is framed
as an independent certification/audit of Green's constant route
(Ben Green, "The number of squares and B_h[g] sets", Acta Arith. C.4 (2001),
§5, eqs. (25)–(27), Theorems 6/11/12/13/17), not as a priority claim.

## What is proved in Lean (`GreenGamma.lean`, Mathlib v4.36.0)

- Test function (Green eq. (25), verified against the paper — note the
  **fourth power**; the quadratic `5/2 - 40(x-1/2)^2` has integral `-5/6 ≠ 2`
  and is a falsifier control in the checker):
  `p(x) = 5/2 - 40 (x - 1/2)^4`, `∫₀¹ p = 2`.
- Fourier transform on ℝ, `p̃(λ) = ∫₀¹ p(x) e^{ixλ} dx` (Green's convention),
  at `λ = πr`: `p̃(πr) = e^{iπr/2} · amp(r)` with `amp` real, and
  - `r` even, `r ≠ 0`: `|p̃(πr)| = 40/(π²r²) - 960/(π⁴r⁴)`;
  - `r` odd: `|p̃(πr)| = 240/(π³r³) - 1920/(π⁵r⁵)` (Green eq. (26)).
- `γ(p) := 2 (Σ_{r≥1} |p̃(πr)|^{4/3})^{-3} > 1/7`.
  Numerically `γ(p) ≈ 0.1429630`, `1/γ(p) ≈ 6.99482` (Green: `S₁ ≈ 0.0839757`,
  `S₂ ≈ 0.1219299`, `γ(p) > 1/7`). Rigorous route: exact rational upper bounds
  for the first 60 terms (coefficient bounds from `3.141592 < π < 3.141593`,
  term bound `q_r` certified by `A_r^4 ≤ q_r^3`), finite sum `≤ 2.407577`;
  tail by odd/even pairing `pair_k ≤ 1.05 k^{-8/3}` (`k ≥ 30`) and integral
  comparison `Σ_{k≥30} k^{-8/3} ≤ ∫₂₉^∞ x^{-8/3} dx = (3/5)29^{-5/3} ≤ 3/(5·273)`;
  total `S ≤ 2.409885`, `S³ ≤ 13.9956 < 14`, i.e. `γ(p) = 2/S³ > 1/7`.

## Constant map (derived, algebra proved in Lean)

With `γ = γ(p)`: Theorem 11 gives `M(f) ≥ ((1+γ)/2) N³ (1+O(N^{-1/7}))`;
`γ > 1/7` gives `(1+γ)/2 > 4/7` (Theorem 13: `M(f) ≥ (4/7)N³` for large `N` —
note `4/7`, not `8/7`). The B3 derivation (Lemma 16 + Theorem 12, §6) gives
`|A|³ ≤ (4/(1+γ)) N (1+o(1))`; `γ > 1/7` gives `4/(1+γ) < 7/2`, i.e.
`A(3,N) ≤ ((7/2)^{1/3}+o(1)) N^{1/3}` (Theorem 17). Similarly B4:
`8/(1+γ) < 7`, `A(4,N) ≤ (7^{1/4}+o(1)) N^{1/4}` (Theorem 15).

## Conditional interface (statement pinned, NOT proved)

Theorem 6 / Theorem 12 (low-frequency energy
`E(X) = Σ_{0<|r|≤X} |f̂(r)|⁴ ≥ γ(p) N⁴ (1 - C(v/N + N²/(v²X) + X²/N))`
on `Z_{2N+v}`) and its consequences are pinned in Lean as
`*_statement` Props / hypothesis-ledger implications only. The Fourier
analysis on `Z_{2N+v}` (Green Lemmas 7–10, Hölder step, Lemma 16 counting,
parameter choices) is the residual wall — not formalized here.

## Checker

`python3 -O check_gamma.py` — exact `Fraction` certificate mirroring the Lean
bounds, mpmath (40 dps) cross-check incl. Green's `S₁, S₂`, falsifier controls
(quadratic `p`; `R = 12` truncation must fail to certify) and boundary controls
(positivity thresholds `π²r² > 24` even / `> 8` odd; term-bound tightness).

## Build

Lean v4.36.0 + Mathlib v4.36.0. `build.sh` compiles against a local Mathlib
cache with `-DwarningAsError=true`; a `lakefile.toml`/`lean-toolchain` pair is
included for a standalone lake build. No Palomar/upstream submission; draft PR
to own repo only, do not merge without review.

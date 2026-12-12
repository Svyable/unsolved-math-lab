# Located excess certificates — a dual-certificate spine for Erdős #36

Status labels (exact): **written + Lean-checked core + computational checker**.
This is internal research, **not submission-ready** under the publication gate
(no full unconditional treatment of an Erdős #36 statement), **not a new
bound**, and **not a classical port**. The definition/formulation below is
new as a reusable certificate spine (CLAIM: novelty of formulation only,
unrefereed); every mathematical ingredient it composes is classical.

## Target

Erdős #36 (minimum overlap): partition `{1, …, 2n} = A ⊔ B`, `|A| = |B| = n`,
`o_k = #{(a, b) ∈ A × B : a − b = k}`, `M(n) = min max_k o_k`. The limiting
constant is open; refereed lower bound 0.379005 (White, arXiv:2201.05704),
upper bound ≈ 0.38093 (Haugland). December 2026 SOCP claims above 0.3805 are
unrefereed CLAIMs and are **not used or duplicated here**.

## New definition

A **located excess certificate** is finite data `(o, w, v, S)`:

- `o` — a nonnegative integer profile (here the overlap profile over shifts
  `k = −(2n−1), …, 2n−1`);
- `w` — nonnegative integer weights *locating* where charge is counted
  (weight `0` at the trivial shift `k = 0` in the uniform instance);
- `v` — integer slack values; `Σ vᵢ²` is the sum-of-squares slack supplied
  by an SOCP / flag-algebra dual certificate;
- `S` — a moment lower bound with `S + Σ vᵢ² ≤ Σ wᵢ oᵢ`.

The **located excess** over a threshold `t` is `Σ (oᵢ − t)₊`, together with
the explicit entries where `oᵢ > t`.

## Theorems (Lean, core-only, `LocatedExcessCertificate.lean`)

- `certificate_sound`: if every `oᵢ ≤ M` and `S + Σ vᵢ² ≤ Σ wᵢ oᵢ`, then
  `S + Σ vᵢ² ≤ M · Σ wᵢ`. A cap with `M · Σ wᵢ < S` is impossible.
- `located_excess_of_mass_surplus`: if `t · |o| < Σ oᵢ`, some explicit entry
  exceeds `t`, and `Σ oᵢ ≤ t·|o| + located excess`.
- `erdos36_averaging_arithmetic`: `n² ≤ M(4n − 2)` with `n ≥ 1` forces
  `n < 4M` — the classical `M > n/4` averaging conclusion, as arithmetic.

The composition is unconditional; the **moment inequality is certificate
data**. For the uniform instance (`w = 1` off `k = 0`, `v` empty, `S = n²`)
it is the counting identity `Σ_k o_k = |A × B| = n²`: each pair `(a, b)`
contributes to exactly one shift `k = a − b`. That identity is proved in
writing here and checked exactly for all partitions at `n ≤ 4` by
`check_certificate.py`; it is **not formalized in Lean for all `n`** — that
is the named wall, along with any nonuniform-weight moment inequality
(Fourier nonpositivity input) that would beat `n/4`.

## Checker (`check_certificate.py`, exact `int`/`Fraction`, no floats)

- Positive: uniform instance exhaustive over all 96 partitions, `n = 2, 3, 4`
  (counting identity, bound `n²/(4n−2) > n/4`, located excess).
- Boundary: `n = 1`, `A = {1}`, profile `[1, 0, 0]`, bound `1/2`, excess
  located at shift `−1`; SOS equality `1 + (2² + 1²) = 3 · (1 + 1)`.
- Falsifiers (must reject, and do): perturbed profile breaking the counting
  identity, negative weight, oversized SOS slack, cap below profile maximum,
  inflated moment. Guards are explicit raises, so `python3 -O` also passes.

Finite checks are evidence for the checker, never a uniform proof.

## Duplicate / license / prior art

- No Svyable repo or unsolved-math-lab branch contains this formulation
  (searched `origin/main` research/formalization, Dec 12 2026); Erdős #652
  and #629 already have Dec 12 Svyable repos and were avoided, as was #1033
  (Palomar-registered flag certificate, Dec 11–12) and the unrefereed #36
  SOCP bound claims.
- Ingredients are classical: Erdős's averaging argument (see White,
  arXiv:2201.05704, for the `Σ o_k = n²` identity and the `n/4` bound),
  Moser's variance bound, White's Fourier/convex-program bound. No code or
  statement text is copied from Formal Conjectures (Apache-2.0) or elsewhere;
  this formulation is written from scratch. If a future port pins the fc
  #36 statement, that file's Apache-2.0 license applies to the port.
- Reuse: the same `(o, w, v, S)` shape accepts flag-algebra density
  certificates (#1033-style) and Sidon kernel-cover duals — profile entries
  become densities/counts, `v` the SOS slack — with `certificate_sound`
  unchanged. Clone inherits the plan, never the status: each front must
  supply and certify its own moment inequality.

## Next flip

One lemma flips this from spine to bound: a Lean-certified moment inequality
for a nonuniform weight family with `S / Σ w > n/4` uniformly in `n`
(equivalently, formalizing the Fourier nonpositivity input behind White's
program in this finite language), or, as the first rung, the all-`n` Lean
counting identity `Σ_k o_k = n²` for a Finset partition. Until then the
honest ceiling is: soundness + location proved, classical `n/4` instance
recovered, no constant improved.

## Replay

```sh
lean -DwarningAsError=true research/erdos36-located-excess/LocatedExcessCertificate.lean
python3 research/erdos36-located-excess/check_certificate.py
python3 -O research/erdos36-located-excess/check_certificate.py
```

Lean is core-only (no Mathlib import); CI pins `leanprover/lean4:v4.33.1`.
`#print axioms` output: standard axioms only (`propext`, `Classical.choice`,
`Quot.sound` subsets; boundary examples axiom-free).

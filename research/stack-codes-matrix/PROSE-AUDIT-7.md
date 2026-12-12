# Prose-candidate audit (7 strongest) + Ramsey C17a bracket extraction

Date: 11 Dec 2026. Method: Tao definition from `teorth/optimizationproblems`
`constants/{11a,85a,20c,10c,49a,75a,6a,17a}.md` (fetched live 11 Dec 2026)
vs the Palomar entry's `Challenge.lean` statement of record at the registered
source commit (Palomar API, registry total 2,564 at fetch). Labels are exact:
`EXACT-VALUE` = formalized constant equals Tao's, value proved;
`EXACT-BOUND` = formalized statement is a bound on Tao's constant as defined,
implication checked definition-by-definition below;
`EXACT-IMPLICATION (weak)` = implication to Tao's constant is exact but the
bound is far from Tao's recorded best; `KILLED` = adjacent statement, no
implication for Tao's constant. No new theorem about any constant is claimed;
the only new proof is the abstract Ramsey extraction lemma (Lean, below).
Nothing submitted anywhere; this is a matrix-join audit.

## Verdicts

| Constant | Candidate | Verdict | Bound/value vs Tao page |
|---|---|---|---|
| C11a | PALOMAR-2026-12-03-000034 | **EXACT-VALUE** | `C11a = √(π/2)`, Tao's asterisked [Tom2026] row |
| C85a | PALOMAR-2026-11-28-000109 | **EXACT-BOUND** | `C85 ≤ 3`, Tao's asterisked [Jac2026] row |
| C20c | PALOMAR-2026-11-28-000105 | **EXACT-BOUND** (one-way, see caveat) | `C20c ≥ √(2π)`, Tao's asterisked [Jac2026] row |
| C10c | PALOMAR-2026-11-29-000042 | **KILLED** (adjacent) | subset discrepancy `≤ 6√n`; no bound on C10c |
| C49a | PALOMAR-2026-10-22-000016 | **EXACT-IMPLICATION (weak)** | `C49 ≤ 2 − 1/144 ≈ 1.993`; Tao best upper `3/2^{2/3} ≈ 1.890` |
| C75a | PALOMAR-2026-09-26-000005 | **EXACT-BOUND** | `C75 ≤ 3/2 − 2.05522·10⁻³⁰`; beats Tao certified `3/2 − 2.18·10⁻³⁴`, weaker than asterisked `3/2 − 2.78621·10⁻¹⁸` |
| C6a | PALOMAR-2026-11-29-000025 (+ fc 6a exact) | **EXACT-BOUND** | `C6a ≥ 0.38234` (Yu); Tao best now `0.382885…`* |

Net classification move (116 unmatched): exact 3 → 8, prose 46 → 40,
none 67 → 68 (C10c prose → none/adjacent; C6a was already exact via fc).
The matrix join itself is unchanged — these Palomar IDs still do not appear
in Tao prose, which is exactly the join gap; what changed is that the
candidate side is now statement-audited, not keyword-matched.

## Per-constant audit

### C11a — EXACT-VALUE
Source `tejasvi/hamming-cube-poincare-lean@a414cc1`, `Challenge.lean`:
`Poincare11a.C11a := sInf {C | ∀ m f, avg |f − avg f| ≤ C · avg (gradNorm f)}`
with cube `Fin m → Bool`, `D f j x = (f x − f (flip j x))/2`,
`gradNorm = √(∑ j, D f j x ^ 2)`, `avg` uniform. Tao: smallest `C` with
`E|f − Ef| ≤ C·E|∇f|` for all `n ≥ 1`, same `D_j`, same `|∇f|`. Differences:
Lean quantifies over `m = 0` too (vacuous: both sides 0) and defines the
constant as `sInf` rather than "smallest"; `C11a_eq : C11a = √(π/2)` plus
`poincare_L1_sharp` (inequality at `√(π/2)`) together give attainment, so
`sInf` = smallest. Exact. Note Tao's [Tom2026] code link is a different repo
(`tejasvi/hamming-cube-poincare@3acfd50`); the Palomar source is
`hamming-cube-poincare-lean@a414cc1` — same claim, statement audited here.

### C85a — EXACT-BOUND
Source `Jac0xb/c85a-norm-bound-lean@7c12274` (commit and Challenge/Solution
SHA-256s match Tao's [Jac2026] row verbatim). `m_H H ε = sInf {‖D‖‖X‖ :
‖[D,X] − 1‖ ≤ ε}`, `C85a H = limsup_{ε→0⁺} log m_H(ε)/log log(1/ε)`,
`c85a_le_three`: for every infinite-dimensional complex Hilbert space `H`
(`InnerProductSpace ℂ H`, `CompleteSpace H`, `¬Module.Finite ℂ H`),
boundedness above of the ratio (so `limsup` is non-vacuous) and `C85a H ≤ 3`.
Tao defines `C85` for a fixed infinite-dimensional complex `H` by the same
`m_H` and limsup; the formalization proves it for all such `H` at once.
`sInf` vs Tao's `inf`: `m_H_pos_and_le` gives `1/4 ≤ m_H(ε)` and the
`O(log³(1/ε) log(34 log(1/ε)))` upper bound, so the set is nonempty and
bounded below — genuine infimum. Exact.

### C20c — EXACT-BOUND, one-way inclusion caveat
Source `Jac0xb/c20c-kls-lower-bound-lean@30c4f5e`;
`klsConstant_ge_sqrt_two_pi : √(2π) ≤ klsConstant` where `klsConstant` is
the `ℝ≥0∞` supremum over `n ≥ 1` of inverse Cheeger constants of isotropic
log-concave measures on `EuclideanSpace ℝ (Fin n)`, Cheeger via outer
Minkowski boundary `liminf (μ(A_ε) − μ A)/ε`, `A_ε = cthickening ε A`.
Matches Tao's definition clause by clause, with two formal narrowings:
log-concave is density `1_S·exp(−V)` for measurable convex `S` and measurable
`V` convex on `S` (Tao: `e^{−V}`, `V : ℝⁿ → ℝ ∪ {+∞}` convex), and isotropic
carries explicit integrability. Both narrowings only shrink the admissible
class, so Lean's constant is `≤` Tao's, and the proved lower bound
`√(2π) ≤` Lean constant therefore implies `√(2π) ≤ C20c` — exact in the
direction used. Equality of the two constants (no non-measurable-potential
measure beats the supremum) is **not** formalized; do not cite this entry as
pinning C20c's definition for upper bounds. Tao page status line still reads
`√3 ≤ C20c ≤ 5√π`; its own [Jac2026] row records `√(2π)` asterisked pending
Palomar registration — that registration now exists (000105), so the
asterisk reason is stale on Tao's side, not ours to edit.

### C10c — KILLED (adjacent, no implication)
Source `yooeonwoo/spencer-six-standard-deviations-lean@46e4c2b`:
`six_standard_deviations : ∀ n (S : Fin n → Finset (Fin n)), ∃ χ : Fin n → ℝ,
(∀ j, χ j = 1 ∨ χ j = −1) ∧ ∀ i, |∑ j ∈ S i, χ j| ≤ 6√n`. This is Spencer for
**subset** families, i.e. matrices `A ∈ {0,1}^{n×n}`. Tao's C10c is the least
`K` with `disc(A) ≤ K√n` for all `A ∈ [−1,1]^{n×n}`. A bound on the
`{0,1}` special case implies nothing for general `A` (the inclusion runs the
wrong way), and `6` is in any case far from Tao's recorded upper bounds
(5.32 Spencer general; 3.999112 [RS2026]; 2.899*). The entry is exact for the
fc `SixStandardDeviations` statement it reproduces — it is a false friend for
C10c. Flip lemma for C10c remains: general `[-1,1]` matrix discrepancy
formalization (e.g. [RS2026] potential method), not this entry.

### C49a — EXACT-IMPLICATION (weak)
Source `mbucic4/erdos-szemeredi-sunflowers@8b5dc7b`. `SetSunflowerFree k F`:
no injective `x : Fin k → Finset α` in `F` with a common pairwise-intersection
core — for `k = 3` exactly Tao's 3-sunflower (distinctness via injectivity).
`set_bound` at `k = 3`: `|F| ≤ 3·(2 − 1/(16·3³))^N = 3·(2 − 1/144)^N` for
`F ⊆ 2^[N]` sunflower-free. Taking `N`-th roots, the prefactor `3` vanishes:
`C49 = lim f(N)^{1/N} ≤ 2 − 1/144 ≈ 1.99306`. Exact implication, but much
weaker than Tao's recorded upper bound `3/2^{2/3} ≈ 1.88988` [NS2017] and
nowhere near the lower-bound frontier `≈1.56787`. `sunflower_conjecture`
(`∃ c < 2`, same bound shape) is the qualitative Erdős–Szemerédi statement.
Value of the entry for the matrix: a locked `< 2` capacity bound, not a
competitive C49a bound. Do not represent as progress on the constant.

### C75a — EXACT-BOUND
Source `troyjlee/tcs-formalizations@55d7c9c`, `Palomar/TSPGap/Challenge.lean`.
`subtourLP n`: `x ≥ 0` on `Sym2 (Fin n)`, degree cuts `cutSum x {v} = 2`,
all nonempty proper cuts `≥ 2` — Tao's SEP constraints (diagonal `x` values
never enter `lpCost` or any cut, so their presence is inert). `IsMetric c`:
`c ≥ 0` + triangle inequality on all triples, symmetry built into `Sym2` —
Tao's metric costs. `song_gap`: for `n ≥ 3`, every metric `c` and feasible
`x`, a Hamiltonian cycle tour with `tourCost ≤ (3/2 − 2.05522·10⁻³⁰)·lpCost c x`.
Taking the infimum over feasible `x` (`lpCost ≥ 0` since `c, x ≥ 0`
off-diagonal) gives `TSP(c) ≤ (3/2 − 2.05522·10⁻³⁰)·SEP(c)`, i.e.
`C75 ≤ 3/2 − 2.05522·10⁻³⁰` for `n ≥ 3`; `n ≤ 2` instances are degenerate
(ratio 1 or undefined) and cannot raise the supremum. Exact. This beats Tao's
certified `3/2 − 2.18·10⁻³⁴` [GKL2024] and is weaker than the asterisked
`3/2 − 2.78621·10⁻¹⁸` [Son2026] row.

### C6a — EXACT-BOUND (fc statement already exact)
Source `yooeonwoo/union-closed-yu-lean@c660bf8`:
`UnionClosed.union_closed.variants.yu`: nonempty ground type, finite
union-closed `A ≠ {∅}` ⟹ some element in `≥ 0.38234·#A` sets — verbatim the
fc Wikipedia statement, and fc `OptimizationConstants/6a.lean` defines
`C6a = sSup {c | ∀ A ⊆ 2^ℕ finite, A ≠ {∅} → union-closed → ∃ i, c·#A ≤ …}`
with `c6a_lower_bound_intermediate : 0.38234 ≤ C6a` as a named variant. The
Palomar theorem therefore discharges exactly that fc variant; ground type
`ℕ` vs arbitrary nonempty type is immaterial (finite families embed).
`A = ∅` is harmless (`0 ≤ 0`); `A = {∅}` exclusion is essential and present
on both sides. Bound is stale vs Tao's current `0.382885…`* rows, but the
statement equivalence is exact.

## Ramsey C17a / Erdős 77 — bracket extraction

PALOMAR-2026-12-11-000041 (Gabriel Dahia, trust qualified,
`gdahia/MulticolourRamsey@4b27456`) `Challenge.lean`:
`exists_eventually_ramseyNumber_fin_two_le_exp_mul_pow' : ∃ δ > 0,
∀ᶠ k in atTop, ramseyNumber ![k,k] ≤ exp(−δ·k)·4^k`, where
`TauCeti.ramseyNumber ![k,k]` is the least `N` forcing a monochromatic `K_k`
in any red/blue edge-colouring of `K_N` — Tao's `R(k)`, fc 77's
`SimpleGraph.diagonalRamsey k` (definition equivalence TauCeti vs fc is
**not** audited here; the extraction below is for the sequence as stated).
Explicit form also registered: `r ≥ 2`, `δ = 2⁻¹⁶⁰·r⁻¹²`,
`k ≥ 2²⁰⁰·r²⁰` ⟹ `R_r(k) ≤ exp(−δk)·r^{rk}`.

Extraction (new, abstract sequence form, Lean-checked — see
`ramsey-bracket/RamseyBracket.lean`): for `R : ℕ → ℝ`, `R ≥ 0`,

- eventual `R k ≤ exp(−δk)·4^k` ⟹ `limsup R k^{1/k} ≤ 4e^{−δ}`
  (`RamseyBracket.limsup_root_le`);
- eventual `c·(√2)^k ≤ R k` for some `c > 0` ⟹ `√2 ≤ liminf R k^{1/k}`
  (`RamseyBracket.sqrt_two_le_liminf_root`, using eventual boundedness of
  the roots from the upper hypothesis);
- combined bracket `RamseyBracket.bracket`:
  `√2 ≤ liminf R^{1/k}` and `limsup R^{1/k} ≤ 4e^{−δ}`.

Applied to `R k = ramseyNumber ![k,k]`: the upper half is unconditional
modulo 000041 (some `δ > 0`, so `limsup ≤ 4e^{−δ} < 4`); with the explicit
`δ = 2⁻¹⁶⁰·2⁻¹² = 2⁻¹⁷²` at `r = 2` it is `4e^{−2⁻¹⁷²}`, far weaker than
Tao's certified `4e^{−0.14/e} ≈ 3.7992` [GNNW2024] — the extraction is a
statement-shape lock, not a competitive bound. The lower half's hypothesis
`c·(√2)^k ≤ R(k)` is Erdős 1947's probabilistic bound shape; it is **not**
formalized in 000041 or here, so the `√2 ≤ liminf` half is conditional on
that input being supplied in Lean. Limit existence/value (fc 77, Erdős $250)
remains open; nothing here claims it.

Lean status: `ramsey-bracket/RamseyBracket.lean` checked exit 0 against
Mathlib (leanprover/lean4:v4.35.0-rc2, erdos-517-lane pin, direct `lean`
with LEAN_PATH to that project's packages; two earlier attempts timed out /
errored under VM load, final run clean). `#print axioms
RamseyBracket.bracket` = `[propext, Classical.choice, Quot.sound]`, zero
sorry. It is a standalone file, not wired into any lake project in this repo
(none exists at root); treat as checked extraction lemma, not a submission
package.

## Residual queue (updated)

1. C10c: general-matrix discrepancy formalization is the flip; Spencer-subset
   entry is closed as adjacent.
2. C20c: definition-equality lemma (measurable-potential restriction) before
   citing 000105 for anything upper-bound-shaped.
3. Ramsey: formalize Erdős `c·(√2)^k ≤ R(k)` lower bound + TauCeti↔fc
   `diagonalRamsey` equivalence to close the bracket against fc 77's
   statement; competitive `δ` needs [GNNW2024], not 000041's `2⁻¹⁷²`.
4. Remaining prose candidates: 40 (was 46); same audit protocol
   (Challenge.lean vs Tao definition, direction-of-inclusion check).

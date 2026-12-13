# Skeptical audit of the split-tail middle strip (commit 50767eb)

**Labels used here.** *Lean-checked* means kernel-checked in this folder's Lean package
(Mathlib `v4.35.0-rc2`, only `propext`, `Classical.choice`, `Quot.sound`, no `sorry`).
*Independently replayed* means re-computed by the Python/Arb checker in `independent/`, which was written
from the prose, not translated from the `.mjs` code. *Replayed (original)* means the repository's own
script was re-run and gave the recorded output. *Written-only* means the argument was read and checked by hand,
with no machine check. These are model-assisted review artifacts. They are not a referee report, and nothing
here claims novelty or priority.

## 0. Frozen objects

| Object | Frozen value |
|---|---|
| Target | Kovalev, *Hardy-type norms of matrices*, arXiv:2607.17373v1, §6, eq. (6.6): (1/n) tr(AᵀB) ≤ ‖A‖_{H⁴} ‖B‖_{H¹} for A,B ∈ ℝ^{n×n}, n > 2, where ‖A‖_{H^p} = (∫_{S^{n−1}} \|Ax\|^p dμ)^{1/p}. In that paper this is the upper half of Conjecture 6.1 (6.3), described as open "at the time of writing". It fails for n = 2. Read from the arXiv HTML on 2026-12-07. |
| Proof text | `ALL-DIMENSIONS.md` (blob `5303749`) plus its dependencies `README.md` (rank compression, F_n), `PINNED-MOMENT-ENVELOPES.md`, `PINNED-ENVELOPE-EXACT.md`, `MOMENT-REFINED-STABLE-RANK.md`, `HIGH-SPIKE-GUARDRAIL.md`, `DIMENSION-3..6.md`, `AXISYMMETRIC-3.md`, all at 50767eb. |
| Checker | `middle-strip.mjs` blob `c4e67b4`, `pinned-envelope-exact.mjs` blob `aff30ca`, `replay.mjs` at 50767eb, Node v24.22.1. |
| Not audited | Later commits `ee50627` and `c81c2f2` on `research/hardy-matrix-dimension-four` (they move the middle strip down to n ≥ 33 and add equality-case claims). §5 has one corroborating check for them. |

Normalisation (from README, re-derived): with aligned singular values and β = squared singular values of B
(mass 1), the ratio equals F_n·Φ(β)/h(β). Here F_n = (n(n+2))^{1/4} E\|G_n\|/n,
Φ(β) = sup{Σ aᵢ√βᵢ : (Σaᵢ²)² + 2Σaᵢ⁴ ≤ 1} is the Gaussian H⁴ dual, and h(β) = E√(ΣβᵢGᵢ²).
I re-derived this from E\|AU\|⁴ = ((Σa²)² + 2Σa⁴)/(n(n+2)) and G = R·U. It checks out (written-only).

## 1. Forward audit (assumptions ⇒ middle strip for every n ≥ 37)

| Step | Claim | Direction check | Status |
|---|---|---|---|
| S1 | F_n ≤ F₃₇ for n ≥ 37 (F_n strictly decreasing, F_n → 1) | The telescoping argument in README is correct: a′(x) < 0 iff x > 2. The per-n integer identity is replayed for n ≤ 10⁴. Arb gives F₃₇⁴ = 1.02595…, inside the checker's rational upper bound. | written-only (+ numerics) |
| S2 | Tail Jensen: Σ_{i>1} log(1+2tβᵢ) ≥ q⁻² log(1+2tSq²) | This lower-bounds the log-Laplace exponent, so it upper-bounds the Laplace transform, so it lower-bounds h. The direction is correct. | **Lean-checked** (`tail_jensen`, in the form X²/Y·log(1+Y/X) ≤ Σ log(1+xᵢ), with xᵢ = 2tβᵢ) |
| S3 | Lowering ℓ ≤ 1/q₊² keeps a lower bound | ℓ ↦ ℓ log(1+a/ℓ) is increasing, so the Laplace transform grows and the half-moment drops. The direction is correct. | **Lean-checked** (`mul_log_one_add_div_mono`, `chisq_laplace_antitone`) |
| S4 | Laplace representation E√X = (1/√π)∫₀^∞ (1−L(u²))/u² du, and "larger Laplace transform pointwise ⇒ smaller E√X" | Standard. | written-only |
| S5 | Concavity in m at fixed ℓ, so it is enough to take the min over the two m-endpoints | √(affine in m) is concave pointwise, and expectation preserves that. | **Lean-checked** pointwise (`sqrt_affine_concave`, `convex_comb_ge_min`). The step to the expectation is written-only. |
| S6 | Trapezoid error ≤ (mesh²/8)∫\|f″\| ≤ 1/8192 with U = 20 and mesh 1/64. Tail ∫_U^∞ f ≥ (1−L(U²))/U. | Uses f(u) = E∫₀^X e^{−su²} ds. The total variation of ∂_u e^{−su²} is 2√(2s/e) ≤ 2√s, and E X^{3/2} ≤ (E X²)^{3/4} ≤ 3^{3/4}, so ∫\|f″\| ≤ 3.04 ≤ 4. **Unstated condition:** E X² = 1 + 2m² + 2S²/ℓ ≤ 3 needs ℓ ≥ 1. It holds because the code uses ℓ = j/64 with j ≥ 64. The code comment "1/2048" on line 32 is a typo; the code subtracts ⌈Q/8192⌉, which matches the prose. | written-only. Bypassed by the replay, which uses certified Arb integration instead of a trapezoid bound. |
| S7 | Dual upper bound: Φ(β) ≤ Φ(U_r) for the uncapped moment-extremal tail (one large entry, r−1 equal entries) at the same (m, S, Q_t), then r → ∞, then the probe bound (1+2x²+2y²)[m/(1+2x) + Sq/(1+2y) + S(1−q)]² | The Cauchy–Schwarz enclosure is valid for **any** probe w ≥ 0 and needs no normalisation. b_r = [S+√((r−1)(rQ−S²))]/r → √Q = Sq. The bracket decreases in q and is affine in m, so the checker correctly uses q₋ and the larger m-endpoint. | Probe inequality **Lean-checked** (`dual_probe_bound`, `dual_probe_bound_unit`). Bracket monotonicity **Lean-checked** (`bracket_antitone_q`, `bracket_le_max_endpoints`). The moment-extremum reduction Φ(β) ≤ Φ(U_r) (triple argument, PINNED-MOMENT-ENVELOPES §1–2) and the r → ∞ limit are **written-only**. |
| S8 | Sandwich: F⁴·U ≤ L⁴, Φ⁴ ≤ U, 0 ≤ L ≤ h ⇒ FΦ ≤ h | — | **Lean-checked** (`sandwich`) |
| S9 | Pruning q²(1−m) > m is infeasible | Σ_{tail} β² ≤ m·S because tail entries are ≤ m. | **Lean-checked** (`tail_sq_le_max_mul_mass`, `SplitTailCover.prune_sound`) |
| S10 | The 244 accepted and 5 pruned boxes cover [1/4, 4/5] × [0, 1] | Closed integer boxes and bisection at ⌊(lo+hi)/2⌋, where both children contain the cut. The root's right edge is ⌊4B/5⌋+1 > 4B/5. q ≤ 1 always, by `tail_sq_le_sq_mass`. | **Lean-checked** (`SplitTailCover.middle_strip_covered`; tree verified by `decide +kernel`, no `native_decide`). Also independently replayed: exact area plus disjoint interiors. |
| S11 | Every accepted box passes the analytic test | — | **Independently replayed** in Arb: 244/244 |

## 2. Reverse audit (conclusion ⇐ obligations)

The goal is F_n·Φ(β)/h(β) ≤ 1 for every aligned spectrum and every n ≥ 3.
- **n ≥ 37, 1/4 ≤ m ≤ 4/5.** This needs S1 ∧ S7 ∧ (S2–S6) ∧ S8 ∧ S10 ∧ S11. All are discharged above. The weakest links are the written-only S7 extremum reduction and S1.
- **n ≥ 37, m ≤ 1/4.** MOMENT-REFINED-STABLE-RANK (stable rank 4, n ≥ 16). Replayed (original): 48/71/163 boxes. I read it but did not re-derive it.
- **n ≥ 33, m ≥ 797/1000.** HIGH-SPIKE-GUARDRAIL (uses F₃₃). Replayed (original): 203,000 coarse plus 24,700 fine boxes. I read it but did not re-derive it. It overlaps the middle strip on [0.797, 0.8].
- **n = 33–36.** At 50767eb this is `pinned-envelope-exact.mjs` on m ∈ [1/4, 1]. Replayed (original): leaves 1320/1473/1575/2040, identical to `pinned-envelope-33-36.json`. The m ≤ 1/4 part uses stable rank 4.
- **n = 7–32.** `pinned-envelope-exact.mjs`. Replayed (original): all 26 dimensions identical to `pinned-envelope-7-32.json` (56,980 leaves, 0 fails). One soundness note: a box with no admissible cap branch is counted as "pruned". That is valid only because the all-caps spectrum m = 1/n is below the stable-rank cut. I checked this by hand for the cut values used.
- **n = 3–6.** DIMENSION-3..6 certificates. `replay.mjs` exits 0 in 234 s. Not re-derived.
- **Zero matrix / sharpness.** The identity gives ratio 1. Trivial.

## 3. Attempts to break the split-tail comparison

- **Bound directions.** Every inequality in S2, S3, S5, S7 and S8 points the right way (table above). None of them reverses at q = 0 (the continuous limit, and the code caps ℓ, which is valid by S3), at q = 1, at m = 1/4, or at m = 4/5.
- **Uniformity in n.** Neither bound depends on n. Padding with zeros changes neither h nor Φ. n enters only through F_n ≤ F₃₇, so the limit n → ∞ is harmless (F_n ↓ 1).
- **Random spectra (floating-point scout, not a proof).** `independent/scout_break.py` drew 143 random capped spectra with n ∈ {37, 40, 60, 100, 200} and m in the strip. There were 0 cases with gamma bound > h(β) and 0 cases with true Φ⁴ > limit probe bound. The largest true ratio seen was 0.9911. A structured grid β = (m, b, k equal) at n = 37 peaked at 0.9948 (m = 1/4, flat tail).
- **Tightness.** The smallest margin over the original 244 boxes is h⁴ − bound = 3.4·10⁻⁴, in the box m ∈ [0.25, 0.2586], q ∈ [0.0625, 0.0703]. It is small but certified; the Arb ball radii are about 10⁻²⁰.
- **Edge n = 33–36.** With my checker the split-tail strip closes for F₃₆ and F₃₅ on the full q range. It does **not** close for F₃₄ or F₃₃ near m = 1/4 and q ≈ 0.01–0.04. Those q are infeasible for n ≤ 36, because q² ≥ 1/(n−1) > 1/36. With q ≥ 1/6 it closes for F₃₃ (155 boxes). So 50767eb correctly does not use the split tail below 37, and the later n ≥ 33, q ≥ 1/6 variant is corroborated.

**Verdict: holds. I found no gap in the frozen middle-strip step.** It remains computer-assisted. It depends on written-only analytic steps (S1, S4, S7's moment-extremum and limit, S6's expectation step) and on region certificates for n ≤ 36 and for the low and high m ranges, which were replayed but not re-derived.

## 4. Independent replay (`independent/`)

```
pip install -r independent/requirements.txt
node independent/dump-boxes.mjs           # re-emit the original 249 leaves (instrumentation only)
python independent/replay_their_boxes.py  # coverage + prune + 244/244 Arb re-certification
python independent/own_bisection.py 37    # fresh bisection, own partition: 219 accepted, 5 pruned, depth 14
python independent/own_bisection.py 33 1/4 4/5 1/6   # q ≥ 1/6 variant: 155 accepted
```

How the checker works:
- It lower-bounds E√(mχ²₁ + Sχ²_ℓ/ℓ) with ℓ = 1/q₊² (cap 10⁶) by Arb's certified `acb.integral` on [10⁻³, 1000].
- It bounds [0, 10⁻³] by ε·f(ε), which is valid because f is decreasing, and the tail by (1−L(U²))/U. It then multiplies by an Arb enclosure of 1/√π.
- It chooses its own probe (x, y) by Nelder–Mead and evaluates the probe bound in exact `Fraction`s.
- It uses an Arb enclosure of F₃₇⁴ from Γ-functions, not the rational π bounds.
- It accepts a box only if the certified ball h_lo⁴ − F⁴·bound is positive and h_lo > 0. The original code does not check h_lo > 0 before raising to the fourth power. That is harmless here, since every value is about 0.7–1.

## 5. Lean package (`lean/`)

Build with `lake build` (the toolchain is `v4.35.0-rc2`, the same Mathlib pin as the gamma-lean bundle). `SplitTail.lean` prints the axioms of all 20 theorems. `tree_check` and `accepted_length` use no axioms; the rest use only the three standard axioms. `gen_tree.py` regenerates the tree term from the dumped leaves.

These parts are **not** formalised: the Gaussian half-moment integral and its trapezoid or Arb evaluation, the moment-extremum triple argument, the r → ∞ padding limit, F_n monotonicity, and the per-box analytic acceptance. The Lean files therefore certify the elementary inequalities and the coverage logic, not the theorem.

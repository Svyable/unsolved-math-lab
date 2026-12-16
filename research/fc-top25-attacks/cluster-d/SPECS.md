# Cluster D — Lamport attack specs

Common contract for every spec: pin `google-deepmind/formal-conjectures@599cfdfc8758de33186b134b3da34563305b7e9c`,
file `FormalConjectures/ErdosProblems/<n>.lean`; re-verify live main before dispatch.
Landing: spec/audit PRs in `Svyable/unsolved-math-lab` under
`research/fc-top25-attacks/cluster-d/`; Lean cores in the named Sven repo branch
(existing clone only — flagged clone = stop, report, no bypass).
Toolchain: repo-pinned Lean (FC v4.33.1 at pin; Sven lanes 4.36.0), build
`-DwarningAsError`, exit 0, zero sorry/admit/native_decide, axioms ⊆
{propext, Classical.choice, Quot.sound}, positive/falsifier/boundary controls.
Report THEOREM | FALSIFIER | EXACT WALL + head SHA + next flip.
Approval boundary: auto-merge own-repo exact-head green scope-clear no-hold only;
Palomar/FC-upstream/Postprint/external/money = Sven's explicit yes.
Win = full unconditional proof of the exact named statement (or exact named
variant, labeled). Anything conditional/computational/transport is labeled so.

---

## D1. Erdős 241 generalization — Bose–Chowla `B_r` (rank 1)

Exact: `theorem erdos_241.variants.generalization (r : ℕ) (hr : r ≥ 2) : BoseChowlaConjecture r`
where `BoseChowlaConjecture r := (fun N ↦ (f N r : ℝ)) ~[atTop] (fun N ↦ (N:ℝ)^((1:ℝ)/r))`
and `f N r` = max |A|, A ⊆ Icc 1 N, all r-multiset sums from A distinct.
Negation: ∃ r ≥ 3, ¬ (f · r ~ N^{1/r}) — i.e. limsup/liminf ratio ≠ 1.
Status: research open; r=2 solved (= Erdős 30 Sidon), r=3 lower Bose–Chowla
(1+o(1))N^{1/3}, upper Green ((7/2)^{1/3}+o(1))N^{1/3}, White μ₂² refinement
≈1.5155. The gap is the upper constant → 1, all r ≥ 3.
Sven adjacency: EXACT BRIDGE. r=2 is his Erdős 30 lane; r=3 upper is Green's B₃
bound already in his program; Sidon counting/LP-dual machinery is the same shape.
Mathlib (verified grep, cached 4.36 Mathlib): asymptotics `IsEquivalent`,
Finset/Multiset API present; no Sidon/B_h-set theory, no autoconvolution μ₂;
Combinatorics/Additive has Energy/Plünnecke–Ruzsa/SubsetSum — build the rest.
Smallest flip: all-r counting API from FC `f` def — distinct r-sums lie in
[r, rN], count of r-multisets ≥ |A|^r/r!, hence polynomial upper bound
`f N r = O(N^{1/r})` with explicit constant, every r. Certifiable now, classical.
Falsifier/kill: a B_r construction with |A| ≥ (1+c)N^{1/r} infinitely often
kills the conjecture (none known); kill our lane if counting API duplicates
existing FC/Sven B₃ work — check first.
Wall: upper constant 1 needs Green/White analytic input formalized (μ₂
autoconvolution lower bound) — that is the mechanism theorem, not counting.
Landing: `Svyable/500` branch `research/erdos241-counting-api`, module
`novel/erdos241/CountingAPI.lean` (adapt to repo layout at dispatch).

## D2. Erdős 652 — distinct distances α_k → ∞ (rank 2)

Exact: `theorem erdos_652 : Tendsto alpha atTop atTop`, α k = sInf of admissible
constants a>0 such that eventually some n-point set has ≥ k points each
determining < a√n distinct distances (`distinctDistancesFrom`, FC util).
Negation: α bounded above.
Status: research SOLVED. Elekes: α_k = O(√k); Mathialagan 2021: bipartite lower
bound ⇒ α_k = Ω(√k); hence α_k = Θ(√k) (FC `variants.order_sqrt`), headline
follows. All FC variants sorry — formalization target, not discovery.
Sven adjacency: CANDIDATE ANALOGY (distinct distances ↔ Sidon differences);
no exact bridge lemma claimed. Do not import Sidon status.
Mathlib: Euclidean geometry/dist API present; `distinctDistancesFrom` is FC
util, not Mathlib; no distinct-distances incidence
theory (Szemerédi–Trotter absent) — Mathialagan proof is the wall.
Smallest flip: LANDED in this PR (`ClusterDCore.lean`):
`tendsto_of_sqrt_le : 0 < c → (∀ᶠ k, c√k ≤ alpha k) → Tendsto alpha atTop atTop`.
Next flip: FC `variants.kth_lower_bound` from Mathialagan, then α k ≥ c√k by
sInf API, then headline by the landed reduction.
Falsifier: c = 0 boundary — reduction must fail (α ≡ 0 counterexample in checker);
kill if Mathialagan statement in FC mismatches paper (audit first).
Landing: reduction here; Mathialagan core `Svyable/500` branch
`research/erdos652-mathialagan`.

## D3. Erdős 1168 — ℵ_{ω+1} partition relation (rank 3)

Exact: `theorem erdos_1168 : ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1))`
(ℵ_{ω+1} ↛ (ℵ_{ω+1}, 3,3,…)^2_{ℵ₀} without GCH).
Negation: the arrow holds in ZFC.
Status: research open; under GCH solved (EHR65, FC `variants.under_GCH` sorry
in FC, proved in Sven's lane). Sven lane state: cofinality colouring e proved,
pair colouring c lift paper-only, Palomar registration unconfirmed — account-page
check only, do NOT submit transversal yaml.
Sven adjacency: EXACT, existing lane (1168/1218 partition calculus).
Mathlib: Cardinal/Ordinal aleph API present; `CardinalCountableColorRamsey`/
`OrdinalCardinalRamsey`/GCH are FC util, not Mathlib (verified grep); no partition-calculus
library — Sven's lane is the library.
Smallest flip: Lean the block/shift lift e→c (the paper-only step), hypotheses
explicit; or prove headline under `2^ℵ_ω = ℵ_{ω+1}` alone (weaker than GCH),
labeled conditional. Never dress as unconditional closure.
Falsifier/kill: if lift needs □/◇-strength coherence not in ZFC+GCH arithmetic,
name it as EXACT WALL; kill duplicate work against 1218 RestrictedStep.
Landing: existing `Svyable/erdos-1168` lane branch; spec/audit here only.

## D4. Erdős 819 — |(A+A)∩[1,N]|, |A|=⌊√N⌋ (rank 4)

Exact: `theorem erdos_819 : (fun N ↦ (f N : ℝ)) ~[atTop] erdos_819.answer`,
`f N` = max over A ⊆ Icc 1 N, |A| = Nat.sqrt N, of #((A+A) ∩ Icc 1 N);
`answer := sorry` — value question, exact statement definitionally loaded.
Negation (meaningful): limsup/liminf of f(N)/N separated, or constant pinned.
Status: research open. Erdős–Freud: (3/8−o(1))N ≤ f(N) ≤ (1/2+o(1))N.
FC already proves `f_le`, `card_add_self_le`, `f_le_half_add_sqrt`, and the
upper variant in-file; lower variant sorry.
Sven adjacency: EXACT BRIDGE to Sidon sumsets (A+A counting, pair-count
budget); Kleitman/matching extremal method candidate for constant improvement.
Mathlib: Finset pointwise A+A present (FC file uses it); no sumset asymptotics.
Smallest flip: Erdős–Freud lower construction formalized ⇒ (3/8−ε)N ≤ f(N)
eventually, exact FC variant statement. Candidate-novel only if constant
moves past 3/8 or upper below 1/2 — prior-art audit gates that language.
Falsifier: construction audit — if extremal example only gives < 3/8, report
exact constant reached, do not round up.
Landing: `Svyable/500` branch `research/erdos819-lower`.

## D5. Erdős 321 — distinct reciprocal subsums R(N) (rank 5)

Exact: `theorem erdos_321 (N : ℕ) : R N = erdos_321.answer N`, R(N) = max |A|,
A ⊆ Icc 1 N, subsum map S ↦ Σ_{n∈S} 1/n injective on powerset A;
`answer := sorry`, plus Θ/O/o variants with sorry answers — value question.
Status: research open. Bleicher–Erdős: N/log N · Π_{i=3}^k log_i N ≤ R(N) ≤
(1/log 2)·log_r N · (same), both FC variants sorry.
Sven adjacency: distinct-subsum counting is Sidon-shaped; 460 reciprocal lane
is ANALOGY (proper/rough sums ≠ subsum injectivity) — no bridge claimed.
Mathlib: iterated log `log^[i]`, Finset powerset; no Egyptian-fraction theory.
Smallest flip: elementary counting upper bound — 2^{|A|} distinct subsums in
[0, H_N] with denominator dividing lcm(1..N) gives explicit (weak) bound;
or injectivity API: A with distinct subsums ⇒ signed ±1 sums distinct.
Falsifier: boundary A = {1,2,3} subsums collide (1 = 1/2+1/3… check exact:
1/1 = 1/2+1/3+1/6 needs 6) — checker must use a true collision, e.g.
{2,3,7,42}: 1/2 = 1/3+1/7+1/42.
Wall: Bleicher–Erdős bounds are analytic number theory; formalization is long.
Landing: `Svyable/500` branch `research/erdos321-counting`.

## D6. Erdős 1186 — monochromatic k-AP density δ_k (rank 6)

Exact: `theorem erdos_1186 : δ =Θ[atTop] erdos_1186.answer`, δ k = liminf
minMonoCount k n / n² over 2-colourings; `answer := sorry` — order-of-magnitude
value question. Variants: vdW δ_k > 0; probabilistic δ_k ≤ 1/((k−1)2^k);
PRS08 δ₃ ∈ [1675/32768, 117/2192], conjecture δ₃ = 117/2192 (open).
Status: research open (order of δ_k). Live FC main adds formal_proof links for
vdW/probabilistic variants — audit before duplicating.
Sven adjacency: CANDIDATE ANALOGY — matching LP-dual/flag method could attack
δ₃ bounds; analogy until an exact flag-algebra lemma crosses.
Mathlib (verified grep): no van der Waerden/Hales–Jewett in cached Mathlib
(Combinatorics/Additive/AP exists); expectation over colourings is buildable.
Smallest flip: probabilistic upper bound from FC defs (count progressions
≤ n²/(2(k−1)), each mono with prob 2^{1−k}) if not already transported.
Falsifier: k=2 boundary δ₂ = 1/2·(1−o(1)) sanity; monoCount test in FC
(`monoCount_three_five = 4`) must replay.
Landing: `Svyable/500` branch `research/erdos1186-probabilistic`.

## D7. Erdős 1026 — monotonic subsequence sums, c=1 (rank 7)

Exact: `theorem erdos_1026 : IsGreatest admissibleConstants 1` (positive
distinct sequences; signed version is definitionally broken — FC note).
Status: research SOLVED. Cambie upper c ≤ 1; Hanani c ≥ 1/√2; weighted
Erdős–Szekeres (k² points, sum 1 ⇒ mono subsequence sum ≥ 1/k) proved
Tidor–Wang–Yang/Wagner, formalized externally (Aristotle; plby/lean-proofs,
FC formal_proof link on variant). Headline sorry in FC.
Sven adjacency: candidate analogy only (Ramsey/monotone).
Smallest flip: transport audit — verify external weighted-ES statement matches
FC `monotonicSubsequenceSums` exactly, then derive `IsGreatest` (upper:
Cambie construction; lower: weighted-ES ⇒ 1 admissible). Credit donors.
Falsifier: statement mismatch (injectivity/positivity/sum normalization) =
FALSIFIER report, no silent patching.
Landing: audit here; Lean transport `Svyable/500` branch `research/erdos1026-transport`.

## D8. Erdős 283 — Egyptian partitions with polynomial weight (rank 8)

Exact: `theorem erdos_283 : ∀ p : ℚ[X], Condition p` — integer-valued p,
leading coeff > 0, no d ≥ 2 dividing all p(n), n ≥ 1 ⇒ eventually every m is
Σ p(n_i) over distinct n_i with Σ 1/n_i = 1 (FC encoding: `Fin (k+1)`,
n 0 = 0, StrictMono, sums over Icc 1 (last k), m : ℤ eventually).
Status: research SOLVED (GPT-5.5 Pro prompted by Price; stronger α>0 version);
Lean formalization external (Shashi456/erdos-formalizations, Opus 4.6 + GPT 5.5
Pro; FC formal_proof link). Graham p=X, Cassels, Burr, Alekseyev, van Doorn
variants all solved, sorry in FC.
Sven adjacency: analogy (reciprocal/Egyptian ↔ 460/321); no exact bridge.
Smallest flip: statement-match audit of external proof vs FC `Condition`
(encoding traps: m over ℤ vs ℕ, k ≥ 1, strict mono with dummy n 0 = 0).
Win = verified transport; mismatch = FALSIFIER with exact diff.
Kill: do not re-prove; transport/audit only. Novelty: none claimed, donor credit.
Landing: audit here; transport branch only if audit passes and Sven approves
upstream-facing work.

## D9. Erdős 590 — Chang ω^ω partition theorem (rank 9)

Exact: `theorem erdos_590 : OrdinalCardinalRamsey (ω ^ ω) (ω ^ ω) 3`
(any red/blue edge colouring of K_{ω^ω}: red K_{ω^ω} or blue K₃).
Status: research SOLVED (Chang 1972; Larson short proof 1973/74; Specker ω²
true, ω^n n≥3 false; Milnor finite m). Lean formalization external
(plby/lean-proofs; FC formal_proof links on headline + Specker variants live).
Sven adjacency: EXACT lane adjacency (ordinal Ramsey ↔ 1168/1218), classical.
Smallest flip: transport audit of external Chang proof vs FC
`OrdinalCardinalRamsey` def (universe u!); or formalize Specker false variant
ω^n, n≥3 if not transported. Credit Chang/Larson/Specker + formalizer.
Falsifier: universe/definition mismatch = FALSIFIER, exact diff named.
Landing: audit here; `Svyable/500` branch `research/erdos590-transport` if clean.

## D10. Erdős 513 — maximum term constant (rank 10)

Exact: `theorem erdos_513 : maxTermConstant = erdos_513.answer`,
maxTermConstant = sup over transcendental entire f of liminf μ(r,f)/M(r,f);
`answer := sorry` — value question. Variants: Clunie–Hayman ≤ 2/π − c;
> 1/2 (Kövári, > 4/7 in ClHa64); live FC adds upper ≤ 31/50 formal_proof.
Status: research open. Sven lane: lower bound 0.58507881967451358 certified by
others (Palomar 2026-12-14-000032); bounds open.
Sven adjacency: EXISTING LANE (514 entire-function growth neighbour; thematic,
not a bridge lemma).
Mathlib: entire functions, iteratedDeriv, liminf present; maximum-term theory absent.
Smallest flip: audit 31/50 upper transport + reproduce lower-bound construction
certificate in Lean; candidate-novel only if a bound actually moves.
Falsifier: exp sanity — liminf ratio for exp is 0 (FC note); any claimed
universal lower bound > 0 for all f is false.
Landing: existing 513/514 lane; audit here.

## D11. Erdős 188 — unit-distance red / blue AP (rank 11)

Exact: `theorem erdos_188 : IsLeast s erdos_188.answer`, s = {k | ∃ blue ⊆ ℂ,
red = univ∖blue has no unit-distance pair, blue has no k-term AP with
difference norm 1}; `answer := sorry` — value question.
Status: research open; 5 ≤ M ≤ 10^7 (Juhász lower, EGMRSS/Tsaturian upper);
nonempty + estimate variants formal_proof on live FC main.
Sven adjacency: candidate analogy (unit distance/AP geometry; Ramsey lane analogy).
Mathlib: ℂ, dist present; `IsAPOfLengthWith` is FC util, not Mathlib
(verified grep); no Euclidean Ramsey theory.
Smallest flip: API — s upward closed (k ∈ s, k ≤ k' ⇒ k' ∈ s) and s.Nonempty
⇒ IsLeast s (sInf s) skeleton, so answer = sInf s once bounds land; then
Juhász M ≥ 5 finite obstruction audit.
Falsifier: k=1,2 boundary — blue AP of length 1/2 always exists unless blue
empty/small; checker verifies small-k exclusion logic.
Landing: `Svyable/500` branch `research/erdos188-api`.

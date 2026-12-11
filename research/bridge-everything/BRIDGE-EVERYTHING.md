# Bridge everything — Dec 10, 2026, 21:56 CST (Sven)

Doctrine: pyramid→bridge→clone; clone inherits proof plan, never proof
status. Per bridge: exact lemma with quantifiers, hypotheses crossed vs
still to prove, shared explanation vs shared premise, mechanism vs rows,
kill condition, cheap test, leverage. Proposed ≠ result. Referee
corrections binding: C* lower 0 limsup-only (all-N unbounded below,
BHP); 2√2/3 machine-verified (Umaru Palomar 000029) not peer-reviewed,
CHO 0.98183 last refereed; quadrant = additive η=d+(v−budget)+e corner
stability, no max-share; JCO ≡ scalar ML under 𝒫 (Front D, strictly-
weaker retracted — one open gate, not two routes); model B ⟹ Sidon
bound proved at written level (Front A), certificate existence untouched.

Post-fragment updates (Dec 10 late): adversarial constraint loop doctrine
(proposer/adversary, exact obstruction feeds next search, win = checked
certificate, loss rules out candidate only unless uniform; container-
dispensed check); finite orbit-only shrink templates near τ=(−1,1)
RETIRED (ML-SHRINK α*=1) — replacement must change template visibility
or usable comparisons. Rows touching ML-SHRINK read with that retirement.

## Counts (51 bridges pinned across 4 families)

- Collatz internal: 11 — proved 5, proposed 3, killed 3
- Sidon internal: 12 — proved 1, proposed 10, killed 1
- Cross: 12 — proved 2, proposed 5, killed 5
- Erdős: 16 — proved 2, proposed 11, killed 3
- **Total: 51 — proved 10, proposed 29, killed 12.**
  (Erdős G7/G8 overlap Sidon S6/ML-OWN; dedupe note in fragment.
  Every kill carries a sharpened successor inheriting no status.)

## Top 5 leverage bridges

1. **S6 model B certificate pricing (lev 10, proposed).** Model B ⟹
   F(N)≤√N+√(ab)N^{1/4}+O(1) proved written; bridge = ∃ exact rational
   model-B parent with 9ab<8 (γ<2√2/3), both covers checked exactly.
   Front B near-miss req=τ+L̂0−G=4.33e-5>0, no γ below floor yet.
   Adversarial loop is the search discipline; win = replayable cert.
2. **E(a)/E001 1168→1218 projection lift (lev 10, proposed).** Uniform
   block/shift rule ∀κ in class lifting cofinality e on ℵ_{ω+1} to pair
   colouring c with χ(c)=κ; kill = □_κ/◇-type extra hypothesis needed.
   Pure shared-explanation test.
3. **CI-11 MB1 222→StepOn quantifier gap (lev 10, proposed)** with
   CI-6 O-8⟺StepOn anti-bridge (proved conditional, lev 10): charts
   consumable only at named B₀>G(z); uniform hblock/hrep rule +
   extension beyond census incl. 180 H_S=∞ survivors is live flip.
4. **S11 kernel comparability boxcar ML ↔ ML_K̄ (lev 9, proposed).**
   Cheapest load-bearing gap, papered over by shared d_N notation;
   without it finite-tradeoff/classification d and JCO/ML_K̄ d are
   different currencies. S1/S4 same tier.
5. **E(f) BNTP ↔ 1168 transversal (lev 9, proposed)** + E(e) 517
   Fejér kernel-removal (9) + E(c) explicit-formula↔820/855 (9,
   premise-grade): same-mechanism questions with exact kill conditions
   (parameter gap; same-constant+containment; identical θ/uniformity/
   constants spec-diff before Lean).

Kills that are results: atlas-426→consuming-stage (type mismatch),
Lemma B leaves ≠ adapter charts, connectivity component ≠ τ-obstruction,
Collatz τ-compactness ≠ Sidon 𝒫-compactness mechanism, Lemma B cylinder
≠ endpoint cluster, C5 cover-all encoding, Hardy→Sidon ε, Fang
location/averaged→JCO, 936 abc as explanation (premise accounting),
bulk extension, soft ownership, qualitative finite tests.

CSV refresh: BRIDGES-1000-REFRESHED.csv applies 15 audited row updates
(csv-refresh.csv) + model-B-proved-written and ML-SHRINK-retired
annotations. Step-matrix annotation still owed (all 1000 rows
pending-step-matrix; mapping pass documented, not faked).

---
# Family 1 — Collatz internal bridges

Doctrine: pyramid → bridge → clone. The clone inherits the proof plan,
never the proof status. Per bridge: source pyramid theorem +
certification level, target obligation, bridge lemma exact with
quantifiers, hypotheses crossed vs still to prove, shared explanation
vs shared premise, mechanism vs rows, kill condition, first cheap test,
leverage 1–10 (one lemma flips the outcome). Proposed ≠ result. No
bridge is claimed proved without the proof in the cited file.
Verdicts: **proved** (in cited file, at stated level) / **proposed** /
**killed** (as stated; a sharpened successor may be proposed).

Notation pinned once: `T` = shortcut map; `Q P c := P c ↔ P (9c−1)`;
`S` = sparse set (ray evaluator, `S c ⟹ c % 144 = 10`); `V c = c` if
`c ∈ S`, else `Kc`, `K = 1769481 = 9·196609`; gate `c` paid at budget
`R` iff `0 < c ∧ c % 9 = 1 ∧ V c < R`; `G(z) = maxᵢ V cᵢ` over gates on
a path; deep seam `z = 8192t`, `t ≡ 1 (mod 3)`, `a = v₂(z) ≥ 13`,
`e₁ = z/2 = 4096t`, `w = 6561t + 1`; consuming stage `B₀ ∈ S ∩
Residual11` with stage hypothesis `Below(B₀)` (true Below at `B₀`).

## State verification (files read, not task text trusted)

- **O-8 ⟺ StepOn Residual11**: verified. `O8Pin.lean` exit 0,
  standard axioms (`o8_iff_stepOn_residual11`:
  `[propext, Classical.choice, Quot.sound]`), abstract in
  `f, S, Residual11, V`, given named inputs `interval`,
  `off_residual11`, rank values, D3 (`front3-o8/O8-PIN.md` §3, §6).
  Consumption iff `G(z) < B₀` (§4, Lean
  `belowMirror_contains_of_gt` / `belowMirror_of_belowTrue` +
  separating converse, written necessity).
- **Template atlas**: exact union density `0.754162` (task's 75.42% is
  rounding), 568 classes, max length 51, survivor cube
  `t ≡ 1054 (mod 2592)`; S-ray proved written conditional on [S-DEF];
  cover-all ⟺ template near every `τ ∈ ℤ₂×ℤ₃`, `τ₃ ≡ 1 (mod 3)`
  (`front1-atlas/ATLAS-COVERALL.md` §§3–6). Not Lean-checked.
  **Refresh**: front1/front2 [O-8 GATE] flags say "O-8 assumed not
  pinned" — stale. Front 3 pinned it: threshold lemma ≡ StepOn
  Residual11, so every chart claim now reads "consumable only at
  stages `B₀ > G(z)`; `Φ(R)` for all `R` assumes StepOn."
- **Bounded complexity**: `Ω(Kz)` for bounded lookahead/length tame
  adapters, Theorems 1–5 written, not Lean; ML-SHRINK at
  `τ = (−1 ∈ ℤ₂, 1 ∈ ℤ₃)`, `α ≥ 1`, computational only under
  excursion cap `α ≤ 4096` (12,389 states) (`front2-lowcost/LOWCOST.md`).
- **Lemma B**: `lemmaB_witness_blocks_finite_refinement` Lean exit 0,
  standard axioms, zero sorry, standalone core-only; draft PR
  collatz #73; label exact "Def-6.3 pre-report refinement only";
  witness construction/census **not** formalized — witness is
  hypothesis/data (`lemma-b-lean/PR-DESCRIPTION.md`, `LemmaB.lean`
  structures `PositiveGapLeaf` / `FiniteRefinement` / `LemmaBWitness`).
  **Refresh vs SYNTHESIS**: C021 "Lean pending" is stale; the blocker
  theorem is now the Lean piece, witness supply remains computational.
- **DeepSeam**: collapse + sharpness at `a ≥ 13`, fixed clocks 1 and
  14 (`T z = z/2`, `T¹⁴(6z+1) = 1 + 6561v < z` for `z = 8192v`),
  Lean exit 0 standard axioms, PR #74; payment of endpoints explicitly
  **not** claimed (`deep-seam/PR-DESCRIPTION.md`). Payment check
  written + computational: at threshold `R = z` arm 1 unpaid for every
  deep-seam `z`; at `R = Kz` both auto-paid but `Kz` is no StepOn
  threshold; no mapped parent `b(z)` in pinned definitions
  (`deep-seam-payment/DEEP-SEAM-PAYMENT.md`, `B-Z-ASSUMPTION.md`).
- **Connectivity**: `PaidGateGlue.lean` exit 0;
  `separating_of_not_reach`, `paid_rep_form`, `bridge_of_reach` zero
  axioms; `reach_iff_universal` standard axioms. Abstract in `f, V`.
  The `Q(b)` instantiation (C003) is a composition, not a separate
  Lean theorem in the files read.
- **SWING**: both-arm same-`c` relation exact counts 0/1/2 at
  `D = 16/24/32`; one-arm relation 159/207/217/220/222 at
  `D = 16/24/32/40/48` does **not** discharge `Q(b)`; both-arm at
  `D = 48` lower bound 9/222, complete sweep not run
  (`swing-reconciliation/SWING-RECONCILIATION.md`). Computational.
  **Refresh vs SYNTHESIS/CSV**: C006 (general two-sided ⇒ `Q(b₀)`
  recovery) is killed as stated — that curve is one-arm. C025 narrow
  kill stands, annotated not overwritten.
- **Atlas 54 mod 1536 / 426 mod 12288 / paid-path certificates
  unassembled**: taken from `bridges-1000/BRIDGES-1000.csv` C002 +
  SYNTHESIS seed labels only; no primary atlas file was in the read
  set, so certification (merged reduction, discharge built) is
  **seed-asserted, not re-verified here**. StepOn 222 survivors /
  `K = 1769481` trichotomy: census computational (222 in-window,
  180 with `H_S = ∞`) + trichotomy written exact
  (`DEEP-SEAM-PAYMENT.md` §1).

## Name collisions killed explicitly

- **Atlas** ≠ atlas: residue atlas (54 classes mod 1536 → 426 mod
  12288, paid-path certificates) vs template atlas (568 chart classes,
  density 0.754162, budget `≤ Kw`). No theorem transfers between them
  by name. CI-1 is about the first; CI-2/CI-4/CI-8 about the second.
- **O-8** ≠ O-8: original O-8 (unfolding of `Below`) is closed;
  adapter "O-8" (threshold step lemma) ≡ StepOn Residual11 (CI-6).
- **S** ≠ S: sparse set `S` vs Lemma B subclass parameter `S : Nat →
  Prop` vs StepOn residual predicate. Lemma B's `S` is arbitrary.
- **G** ≠ G: gate cost `G(z) = max V cᵢ` vs Lemma B gap
  `G = 2^c − 3^o`. **H** ≠ H: Lemma B bridge height vs census `H_S`.
- **Paid** ≠ paid: `Paid(R,c)` (`V c < R`) vs SWING paid parent
  (`c ∈ S ∧ c < b`, i.e. `Paid(b,c)` with `R = b`) vs `AdjacentPaid`
  predicate on parents. **Arm 1** ≠ arm 1: deep-seam `e₁ = 4096t` vs
  survivor arm `56 + 81j`. **Both-arm** ≠ both-arm: SWING same `c`
  both arms vs adapter `c₁ ≠ c₂` allowed vs M1 representatives of both
  arms in paid interval (CI-5, CI-11).
- **Survivor** ≠ survivor: 222 census survivors (`S ∩ Residual11`
  in-window) vs uncovered residue class of a named atlas (i-refutation)
  vs profinite point `τ` with no template (ii-obstruction). Only the
  last rules out a strategy.
- **B / b / B₀ / b₀**: consuming sparse parent `B₀`; survivor parent
  `b(j)`; smaller parent `b₀(j)`; hypothetical mapped parent `b(z)` —
  does not exist in pinned definitions. **R**: budget threshold vs
  residual predicate vs rank. **Bridge**: `Bridge P z := P z → P (6z+1)`
  vs bridge lemma in this fragment's sense.

---

## CI-1 (a) — Residue-atlas 426 assembly ↔ StepOn 222 / O-8 consumption stage

- **Source pyramid**: atlas reduction 54 mod 1536 merged, 426 classes
  mod 12288 remain, paid-path discharge built, arithmetic certificates
  unassembled (CSV C002, seed-asserted, not re-verified here).
  Template-atlas charts budget `≤ Kw`, cheapest `≳ 3456z`
  (front1, written + computational).
- **Target obligation**: StepOn Residual11:
  `∀ P invariant, ∀ B₀, 0 < B₀ → S B₀ → Residual11 B₀ → Below(B₀) →
  Q P B₀`; consumption of any chart at stage `B₀` iff `G(z) < B₀`
  (front3 §4, Lean + written).
- **Bridge lemma (naive form, as posed)**: "∀ one of the 426 classes,
  an assembled certificate supplies a consuming stage `B₀` (and
  `z = z(B₀)`) at which StepOn's 222-survivor obligation is consumed."
  **Killed.** Quantifier mismatch is total: assembly is
  `∀ class ∈ finite list, ∃ paid path (length may depend on class)`
  — a finite, class-indexed, termination-shaped certificate. A
  consuming stage is `∃ B₀ ∈ S ∩ Residual11` with `G(z) < B₀` **and**
  a pinned relation expressing the bridge obligation at `z` as part
  of stage `B₀`'s goal. Assembly supplies no `B₀`, no `z(B₀)`, no
  `Below(B₀)` source; and if assembly + reduction close all classes,
  Collatz is proved outright and StepOn is redundant — the bridge
  does not feed StepOn, it bypasses it. Symmetrically, template-atlas
  charts do not supply `B₀` either: budget `R = Kw` certifies
  consumability only at stages `B₀ > Kw ≳ 1.4·10⁶·z`, and no such
  stage with `z = z(B₀)` is pinned anywhere (front3 §4).
- **Successor (proposed, exact)**: `∀ chart class C, ∀ t ∈ C large,
  ∃ B₀, S B₀ ∧ Residual11 B₀ ∧ G(z(t)) < B₀ ∧ Rel(B₀, z(t))`, where
  `Rel` states that `Bridge P z(t)` is required for `Q P B₀` inside a
  strengthened induction carrying bridge conclusions. `Rel` is the
  missing definition, not a detail: without it the existential is
  vacuous-late (take any huge `B₀`; unboundedness of
  `S ∩ Residual11` is itself unproved and, per front3 §5, neither
  necessary nor sufficient).
- **Crossed**: consumption discipline `G(z) < B₀`, circularity for
  `R > B₀` (Lean). **Still to prove**: assembly rule itself (426
  certificates as one rule, not 426 batches — C002's own condition);
  `Rel`; any `B₀` exhibition.
- **Explanation vs premise**: shared premise only (both are sufficient
  reductions to Collatz). Assembly explaining StepOn would need the
  class↔parent correspondence, which does not exist.
- **Mechanism vs rows**: assembly-as-rule is mechanism; 426 assembled
  rows are rows. The cross-bridge as posed is neither — it is a
  type error between finite class list and ∀-parent stage.
- **Kill condition**: already met for naive form (no `B₀`, no `Rel`
  in any cited file). Successor dies if `Rel` forces `B₀ = O(z)`
  while chart budgets stay `≳ 3456z` (then `G(z) < B₀` fails on every
  covered class).
- **First cheap test**: take the cheapest chart class
  (`t ≡ 7 (mod 72)`, budget `≈3456z`); write down candidate `B₀(t)`
  affine in `t` with `B₀ % 144 = 10` and check `S B₀ ∧ Residual11 B₀`
  computationally on samples. Expected failure mode: `S`-membership
  intermittent (ray-decided), killing affine `B₀(t)` — that is the
  S-ray phenomenon (CI-7) on the parent side.
- **Leverage: 4** for the cross-bridge (assembly alone is 10 as a
  standalone route; it does not flip StepOn). **Verdict: killed**
  (naive), successor proposed.

## CI-2 (b) — Lemma B finite-refinement block ↔ atlas/adapter finite chart families

- **Source pyramid**: `lemmaB_witness_blocks_finite_refinement` —
  `∀ {S pref H}, LemmaBWitness S pref → ¬ Nonempty
  (FiniteRefinement S pref H)`, Lean exit 0 standard axioms
  (`lemma-b-lean/LemmaB.lean`). Leaves: finite list of
  `PositiveGapLeaf` — coset `n % 2^m = r`, gap `2^c − 3^o > 0`,
  threshold `b + H·3^o ≤ H·2^c`, validity `∀ n ∈ S` on coset,
  `pref n c = o`. Witness: nested 2-adic cylinders inside `S`,
  prefix forcing, every gap `2^c < 3^(oddCount c)`, `c ≥ 1`.
  Label: Def-6.3 pre-report refinement only.
- **Target obligation**: finite template atlas cover-all at budget
  `≤ Kw` (front1 §4: ⟺ template near every `τ ∈ ℤ₂×ℤ₃`), and
  residue-atlas refinement (426 classes, splitting mod `2^k`).
- **Bridge lemma (naive form)**: "Lemma B witness blocks finite chart
  atlases." **Killed as stated — different leaf class.** Adapter
  charts are joint two-arm objects: validity class mod `2^p3^q`
  (3-part present; Lemma B cosets are mod `2^m` only), gates
  `cᵢ(t) = αᵢt + βᵢ`, `αᵢ = 2^A3^B`, paid iff `V cᵢ < R`; a chart
  certifies `Reach(R, e₁, w)`, not a halving-prefix descent
  `U(n) = (3^o n + b)/2^c` of members `n > H`. No chart field gives
  `pref n c = o`, no threshold `ceil(b/G) ≤ H` is checked, and
  `cᵢ < w` (gate below arm 2) is not positive gap `2^c > 3^o`.
  Residue-atlas leaves (paid paths on mod-12288 classes) likewise
  carry no `(o, c, b, pref)` data. And no Lemma B witness is supplied
  for any adapter `t`-class or survivor subclass — witnesses exist
  (computationally) only for Velazquez pre-report subclasses.
- **Successor (proposed, exact restriction lemma)**: `∀ subclass
  S₀ ⊆ {t : t ≡ 1 (mod 3)}, ∀ finite chart family F covering all
  large t ∈ S₀ at budget ≤ Kw, if every chart of F restricts on S₀
  to a PositiveGapLeaf (explicit m, r, o, c, b with gap_pos,
  threshold, pref-validity) and S₀ carries a LemmaBWitness, then
  False.` Both hypotheses are load-bearing and currently unproved
  for every candidate `S₀`. Note the direction: Lemma B would then
  kill cover-all **on `S₀`**, i.e. produce a (ii)-obstruction
  localized to `S₀` — the first such obstruction anywhere in the
  adapter program, if the restriction ever holds.
- **Crossed**: blocker theorem itself (Lean); compactness shape
  (finite cover ⟺ no profinite obstruction) on both sides (CI-9).
  **Still to prove**: chart→leaf restriction (the whole bridge);
  witness for an adapter subclass; `pref` identification with
  template move counts.
- **Explanation vs premise**: potentially shared explanation — one
  2-adic negative-gap point explaining why finite positive-gap
  refinement fails in both pyramids — but only after restriction;
  today it is shared vocabulary ("finite", "refinement", "leaf"),
  which is exactly the collision to kill.
- **Mechanism vs rows**: mechanism (one witness kills all depths).
  That is why the restriction lemma, if true, flips cover-all.
- **Kill condition**: exhibit one chart class covering a subclass
  with a Lemma B witness where restriction provably fails (e.g. every
  chart on the subclass uses a gate with `α` divisible by 3 in a way
  no `2^m`-coset leaf encodes, or threshold fails at every `H`).
  Cheaper kill: show chart validity essentially needs the `3^q`
  modulus on every subclass carrying a witness.
- **First cheap test**: take one explicit chart (`t ≡ 7 (mod 72)`,
  length 41, front1 §3); extract its move sequence, compute the
  induced affine map on `t`, and try to fill `PositiveGapLeaf`
  fields: is there `(o, c)` with `2^c > 3^o` and `pref`-validity on
  the coset? One chart, exact arithmetic, decides whether restriction
  is even type-correct.
- **Leverage: 7**. **Verdict: killed** (naive), restriction successor
  proposed.

## CI-3 (c) — Deep-seam endpoints ↔ paid gates / consuming stage

- **Source pyramid**: DeepSeam Lean exit 0 standard axioms:
  `collapse_even/odd`, `collapse_*_below` (`a ≥ 13` sharp),
  `fixed_clock` (clocks 1 and 14), `deep_seam_bridge` (termination of
  both arms reduces to endpoints `< z`). Payment analysis written +
  computational (`DEEP-SEAM-PAYMENT.md`, `B-Z-ASSUMPTION.md`).
- **Target obligation**: `Bridge P z` consumed inside StepOn at a
  named stage `B₀`, i.e. `Reach(R, e₁, w)` with `G(z) < R ≤ B₀` plus
  `Below(B₀)` (extraction Lean: `bridge_of_reach`, zero axioms).
- **Bridge lemma (exact, three forms)**:
  1. *Direct substitution* `B₀ := z` (or `e₁`, or `w`): **killed**,
     written proof. `v₂(z) ≥ 13`, `z % 3 = 2`, `z ∉ S`; StepOn parents
     have `B₀ % 144 = 10`, `v₂(B₀) = 1`. Threshold `R = z`: both
     endpoints middle-band (`e < z ≤ Ke`), payment ⟺ `e ∈ S`;
     `e₁ ∉ S` for **every** deep-seam `z` (`v₂(e₁) ≥ 12` vs
     `S ⟹ v₂ = 1`); `w ∉ S` except thin subclass `a = 13`,
     `u ≡ 25 (mod 48)`, where membership is intermittent
     (3028/20000 computational). Threshold `R = Kz`: both auto-paid,
     but `Kz` is not a StepOn threshold (`B₀ = Kz` impossible mod 144);
     usable only in global `V`-rank induction, where non-sparse `z`
     was already easy.
  2. *Consumable extraction* (proved conditional): `∀ P invariant,
     ∀ R B₀, G(z) < R ≤ B₀ → Below(B₀) → Reach(R, e₁, w) →
     Bridge P z` — Lean glue + front3 §4. Crossed fully; it is
     conditional on exhibiting `Reach` with `G(z) < B₀` and on `Rel`
     (CI-1) making `Bridge P z` part of stage `B₀`'s work.
  3. *Endpoint payment* (proposed): `∀ P invariant, ∀ z, 8192 ∣ z →
     z ≡ 2 (mod 3) → (∀ admitted c, V c < z → Q P c) →
     (P (z/2) ↔ P 1) ∧ (P w ↔ P 1)`. Written assessment in source:
     not obviously easier than the bridge obligation; conclusion is
     termination-type information about 1-mod-3 integers the sparse
     machinery does not pay at all.
- **Crossed**: descent identities, sharpness, endpoint pins,
  failure-set characterizations (written exact), extraction
  (Lean). **Still to prove**: any `Reach(R, e₁, w)` with
  `G(z) < B₀` at a pinned `B₀` with `Rel(B₀, z)`; endpoint payment.
  Cheapest known charts `G ≳ 3456z` are late by factor `≳ 3456`
  against any `B₀ = O(z)` reading.
- **Explanation vs premise**: descent-below-`z` and payment-below-`B₀`
  share the word "below" and nothing else — numeric descent vs rank
  payment (`V e < B₀`, admittedness). Shared premise: invariance of
  `P`. The bridge, if built, is explanation: one mechanism paying
  1-mod-3 endpoints.
- **Mechanism vs rows**: mechanism. Fixed clocks 1/14 are uniform
  over the class; payment failure of arm 1 is uniform too — the
  obstruction is a congruence invariant (`v₂`), not row count.
- **Kill condition**: form 3 dies if a separating invariant
  `P` (CI-4) satisfies the hypothesis and falsifies an endpoint
  comparison — equivalently no `Reach(z, e₁, w)`-type path at budget
  `z`. Form 2 is already proved; its usability dies with `Rel`.
- **First cheap test**: for `z = 8192` (smallest seam), compute
  minimal gate cost `G(z)` exactly over bounded paths and compare
  against every candidate `B₀` shape (`z`, `Kz`, nearest
  `S ∩ Residual11` parent). Source already has `G ≥ V(19) ≈ 4100z`
  for this instance (ADAPTER-VERDICT) — one instance, exact, shows
  the late-chart phenomenon at the smallest scale.
- **Leverage: 8**. **Verdict: proved** (extraction conditional +
  direct-substitution kill), endpoint-payment successor proposed.

## CI-4 (d) — Connectivity components ↔ τ-template invariant / ML-SHRINK

- **Source pyramid**: `reach_iff_universal` + `separating_of_not_reach`
  Lean (standard / zero axioms): `Reach(R, x, y) ↔ ∀ P invariant
  respecting paid gates at R, P x ↔ P y`; failure gives separating
  component `P = Reach(R, ·, x)`. Front1 compactness (written):
  finite atlas at budget `≤ Kw` ⟺ `∀ τ ∈ ℤ₂×ℤ₃, τ₃ ≡ 1 (mod 3),
  ∃ template valid near τ, gates eventually c < w`. Front2
  ML-SHRINK (computational, capped): at `τ = (−1, 1)` every
  orbit-only template from `x = t` has slope `α ≥ 1`.
- **Target obligation**: (ii)-obstruction or cover-all for the
  adapter; `o(Kz)` budget via pre-gate shrink.
- **Bridge lemma (naive form)**: "separating component at budget `R`
  = profinite point `τ` with no template = ML-SHRINK invariant."
  **Killed as identification; three different objects.**
  (i) Separating component is budget-indexed and pointwise:
  `¬Reach(R, e₁(t), w(t))` for one `t`, one `R`; components merge as
  `R` grows (at unbounded `R`, zero-gate path exists iff both orbits
  reach 1 — negative burner). (ii) `τ`-obstruction is uniform:
  no template on any neighbourhood, i.e. path complexity blows up
  along every sequence `t → τ` within template form. Pointwise
  `Reach(Kw, e₁(t), w(t))` for all `t` near `τ` does **not** give a
  template near `τ` (length/gates may be unbounded in `t`), and
  `¬Reach` at one `t` does not give `τ`. (iii) ML-SHRINK is about
  orbit-only slope from `x = t` before any gate; a template near
  `τ` at budget `Kw` may pay gates of slope up to 6561 — ML-SHRINK
  (`α ≥ 1`) does not obstruct it, and template existence near `τ`
  does not refute ML-SHRINK. Note also deep-seam "descent"
  `w = (6561/8192)z < z` is slope 6561 in `t`, not shrink below
  `α = 1` in `t`: no collision with ML-SHRINK.
- **Successor (proposed, exact uniformity bridge)**:
  `(∀ τ, ∃ neighbourhood U_τ, ∃ L_τ, ∀ t ∈ U_τ ∩ ℤ large,
  ∃ Reach(Kw, e₁(t), w(t)) path of template complexity ≤ L_τ
  valid on a clopen subclass of U_τ) ⟺ finite atlas cover-all.`
  Forward is front1 compactness; the content is the converse
  direction as a **complexity** statement: cover-all fails iff
  `∃ τ` along which minimal template complexity → ∞. Separating
  components enter only as the pointwise dual at fixed `R = Kw`:
  `τ`-obstruction implies `∀ neighbourhood U, ∃ t ∈ U` with either
  `¬Reach(Kw, e₁(t), w(t))` or minimal complexity exceeding any
  preassigned bound — the disjunction is the honest statement;
  collapsing it to pure `¬Reach` is the killed form.
- **Crossed**: pointwise iff (Lean), compactness equivalence
  (written), ML-SHRINK capped evidence. **Still to prove**:
  complexity blow-up characterization; ML-SHRINK uncapped
  (excursions `α > 4096` not excluded; invariant `ξ₂ ≤ −1, ξ₃ ≥ 1`
  preservation under `H`/`P` is the missing step, front2 §6);
  any `τ` with no template.
- **Explanation vs premise**: compactness duality is shared
  explanation across front1/Lemma B (CI-9); separating component is
  shared premise (the pointwise dual). ML-SHRINK shares only the
  profinite address `τ`.
- **Mechanism vs rows**: mechanism — uniformity over `τ` is exactly
  Sven's ∀-survivor-rule filter; pointwise paths are rows.
- **Kill condition**: successor dies if minimal template complexity
  stays bounded near every `τ` yet no finite atlas exists (would
  break compactness — i.e. template validity classes not clopen as
  claimed), or if complexity blows up at some `τ` while a finite
  atlas still covers (same break, other side). ML-SHRINK dies by one
  explicit orbit-only shrink template near `τ` with `α < 1`,
  excursion `> 4096` allowed.
- **First cheap test**: intersect the 568-class atlas with
  `τ`-neighbourhoods `t ≡ −1 (mod 2^k), t ≡ 1 (mod 3^l)` for
  `k, l ≤ 12`: exact covered density per neighbourhood and minimal
  covering template length vs `(k, l)`. Growth ⇒ complexity blow-up
  clue at the ML-SHRINK point; bounded ⇒ `τ = (−1,1)` is covered
  and ML-SHRINK is orthogonal to cover-all, as suspected.
- **Leverage: 9**. **Verdict: killed** (identification), uniformity
  successor proposed.

## CI-5 (e) — SWING both-arm ↔ adapter both-arm payment

- **Source pyramid**: SWING relation computational exact:
  `∃ c ∈ S, c < b, T^i(b) = T^j(c) ∧ T^i'(9b−1) = T^j'(9c−1)`,
  `i,j,i',j' ≤ D`; counts 0/1/2 at `D = 16/24/32`, ≥9/222 at
  `D = 48` (lower bound). Adapter `paid_rep_form` Lean zero axioms:
  `PaidRepresentative(R, e₁, c₁) → PaidRepresentative(R, w, c₂) →
  OrbitReach(9c₁−1, 9c₂−1) → Reach(R, e₁, w)`, `c₁ ≠ c₂` allowed.
- **Target obligation**: `Q P b` at stage `b` from `Below(b)`;
  `Bridge P z` from `Reach(R, e₁, w)`.
- **Bridge lemma (exact subsumption, proved by instantiation)**:
  `∀ b c, c ∈ S → c < b → OrbitReach(b, c) →
  OrbitReach(9b−1, 9c−1) → Reach(b, b, 9b−1)`, hence with
  `Below(b)`, `Q P b`. Proof: `paid_rep_form` with endpoints
  `(b, 9b−1)`, `c₁ = c₂ = c`, `R = b`; `Paid(b, c)` from
  `c ∈ S ∧ c < b` (`V c = c < b`, admittedness from `S`);
  `OrbitReach(9c−1, 9c−1)` by refl. Components Lean; instantiation
  written here, not a separate Lean theorem in cited files.
  **Converse killed**: adapter form is strictly weaker in four
  independent ways — distinct gates `c₁ ≠ c₂`; non-sparse gates with
  `V c < R` (no `c ∈ S` needed); budget `R ≠ b` (but then
  consumability needs `R ≤ B₀`, CI-1/CI-3 — adapter success at
  `R > b` does not discharge stage `b`); multi-gate paths beyond
  one-gate-per-arm normal form (`paid_rep_form` is sufficient, not
  necessary). Therefore SWING's 0/1/2 refutes the same-parent
  shallow relation only; it does not obstruct adapter payment, and
  one-arm saturation 222/222 discharges nothing (second arm is
  load-bearing: `Q(b) ⇔ Q(c)` needs both meetings).
- **Generalized form (exact residual)**: `Reach(b, b, 9b−1)` +
  `Below(b)` ⟹ `Q P b`, and by separating converse, if
  `¬Reach(b, b, 9b−1)` no argument from `Below(b)` + invariance
  alone extracts `Q P b`. So "both-arm payment at budget `b`" is not
  a route around StepOn; it is StepOn's per-stage content in path
  language (cf. CI-6). SWING was the one-gate, same-parent,
  shallow-depth special case of the exact obligation.
- **Crossed**: `paid_rep_form`, extraction, separating converse
  (Lean); SWING counts (computational exact for stated relation).
  **Still to prove**: any survivor with `Reach(b, b, 9b−1)` via
  distinct/multi gates at budget `b` (i.e. `G < b`, gates sparse
  below `b` or non-sparse below `b/K`); complete both-arm sweep
  `D = 40/48` (low leverage per source).
- **Explanation vs premise**: shared explanation — both are the
  two-arm comparison `P(b) ↔ P(9b−1)` transported along invariance;
  SWING's same-`c` requirement was an unnecessary restriction the
  adapter form removes. The real constraint both share is
  consumability `G < b`.
- **Mechanism vs rows**: mechanism (relation shape), counts are rows.
- **Kill condition**: subsumption is proved; the revival hope
  ("adapter generality routes survivors at budget `b`") dies if
  minimal gate cost `G_min(b) ≥ b` for all 222 survivors under
  unbounded search with separating-component certificate per
  survivor — that would be a (ii)-style obstruction at stage scale.
- **First cheap test**: for the 222 survivors, search two-gate
  `c₁ ≠ c₂` paid-representative paths at budget `R = b` with
  `cᵢ ∈ S, cᵢ < b`, depth `≤ 48` per side (candidate-first:
  enumerate `Cb`, test arm 2 per candidate, per source §5).
  Any hit beats SWING's 9/222 lower bound and proves generality
  buys rows; zero hits at depth 48 is a bounded miss, not a kill.
- **Leverage: 6**. **Verdict: proved** (subsumption + converse
  kill), generalized revival proposed.

## CI-6 — O-8 threshold lemma ⟺ StepOn Residual11 (the anti-bridge)

- **Source pyramid**: `o8_iff_stepOn_residual11` Lean exit 0 standard
  axioms, given `interval`, `off_residual11`, rank values, D3
  (front3 §§2–3). Non-sparse case discharged by `interval` alone;
  sparse non-residual upstream; sparse residual case **is** StepOn.
- **Target obligation**: strengthened induction `Φ(R) = Below(R) ∧
  ∀ deep z, Reach(R, e₁, w) → Bridge P z` for all `R`.
- **Bridge lemma (exact, proved conditional)**:
  `(∀ P invariant, ∀ c admitted, Below(V c) → Q P c) ↔
  StepOn Residual11`, given named inputs. Corollary written:
  with `collatz_iff_stepOn_residual11` inputs, `O8 ↔ Collatz`.
  No weaker threshold lemma runs `below_all_of_step` for all
  thresholds.
- **Crossed**: the equivalence, mirror/true Below identification
  `BelowMirror(V c) = BelowTrue(c)`, circularity bounds. **Still to
  prove**: StepOn Residual11 itself; named inputs' upstream landing
  (consumed, not redone). Unboundedness of `S ∩ Residual11`:
  unproved, census-only, and proved irrelevant both directions
  (written, front3 §5) — do not spend adapter effort on infinitude.
- **Explanation vs premise**: pure shared premise — reformulation,
  not explanation. Its value is negative: it kills `Φ(R)`-for-all-`R`
  as a route around the residual and reprices every chart claim to
  consumability `G(z) < B₀`.
- **Mechanism vs rows**: mechanism-level kill (quantifier shape),
  applies to every chart family at once.
- **Kill condition**: none available short of refuting named inputs;
  it is equivalent to the conjecture modulo those inputs.
- **First cheap test**: none — already Lean-checked. Cheap
  *consequence* test: re-flag every front1/front2 budget claim with
  consuming stage `B₀` or "none — path existence only" (front3 §4
  flags 1–5); any claim that cannot be flagged was assuming O-8.
- **Leverage: 10** (one lemma flips the whole adapter program from
  "assume threshold induction" to "exhibit `B₀` with `G(z) < B₀`").
  **Verdict: proved** (conditional on named inputs, as stated).

## CI-7 — S-ray (no AP in S) ↔ sparse-gate loophole / endpoint intermittency

- **Source pyramid**: S-ray theorem written proof conditional on
  [S-DEF] (evaluator = pinned `S`): `|S ∩ [1,X]| = o(X)`, no AP
  contained in `S`; gate classification + sparse-loophole closure at
  every budget tier (front1 §§4–5). Finite checks `sray_check.py`
  exit 0. Not Lean-checked.
- **Target obligations**: (i) adapter charts with sparse gates
  `c(t) ∈ S` for all large `t` in a class (negative burner's exact
  loophole); (ii) deep-seam `w ∈ S` on `a = 13, u ≡ 25 (mod 48)`
  subclass, `w = 164026 + 314928s` (CI-3); (iii) affine consuming
  parent `B₀(t)` (CI-1 cheap test).
- **Bridge lemma (exact, proved written modulo [S-DEF])**:
  `∀ α = 2^A3^B > 0, ∀ residue class C mod 2^p3^q, ¬(∀ large t ∈ C,
  αt + β ∈ S)`. Hence: every budget-`≤ Kw` chart has all gates
  eventually `c < w` (congruence-only); no sparse-gate chart at any
  tier; `w`-arm payment on the thin subclass is intermittent, never
  eventually-always; no affine `B₀(t)` is eventually always in `S`.
  One theorem, three pyramids' loopholes closed — this is the
  cleanest shared-explanation bridge in the family.
- **Crossed**: density-zero + classification (written). **Still to
  prove**: [S-DEF] identification Lean-side (pinned `S` =
  18,822-ray evaluator); quantitative rate (density fit
  `~X^(−0.05)` is census, not theorem — do not clone the rate).
- **Explanation vs premise**: shared explanation (survival ⇒ many
  odd steps ⇒ parity-pattern rarity ⇒ density zero).
- **Mechanism vs rows**: mechanism; intermittency counts
  (3028/20000) are rows it explains.
- **Kill condition**: [S-DEF] fails — pinned `S` strictly larger
  than evaluator `S` with an AP inside. That is a definitional
  audit question, decidable by reading upstream `sparse`/`liveRay`
  against the evaluator.
- **First cheap test**: audit one ray family end-to-end: pinned
  definition vs evaluator on sampled `c = b + dτ`, exact agreement
  check. (D3 already gives `S c → admitted` definitionally; the
  density argument needs the full ray form.)
- **Leverage: 7**. **Verdict: proved** (written, conditional on
  [S-DEF] as stated).

## CI-8 — Bounded-complexity Ω(Kz) ↔ finite-atlas consumability pricing

- **Source pyramid**: front2 Theorems 2–4 written: gate slope `α`,
  lookahead `M` ⟹ `αM ≥ 1`, class density `≤ 3α`; bounded lookahead
  `M ≤ M₀` tame adapter ⟹ `c ≥ t/M₀ − B₀`, `G(z) = Ω(Kz)` explicit
  constants; finite atlas of `N` tame templates ⟹ budget
  `> εt − B₀` on relative density `≥ 1 − 3Nε`.
- **Target obligation**: consumability `G(z) < B₀` with `B₀ = O(z)`
  (any z-scale stage reading), finite atlas cover-all.
- **Bridge lemma (proposed composition, exact)**: `∀ finite tame
  atlas F covering all large t ≡ 1 (mod 3), ∀ C > 0, if every chart
  of F is consumable at stages B₀ ≤ Cz then max lookahead
  M₀ ≳ K/(8192C)` — derivation: non-sparse gate `V c = Kc ≥
  K(t/M₀ − B₀)` must be `< Cz = 8192Ct`; sparse-gate escape on a
  whole class is closed by CI-7; small-slope classes are thin
  (density `≤ 3α`) so covering density 1 forces the stated
  lookahead somewhere. Components written in front2/front1; the
  composition as stated is **not** in the cited files — proposed,
  not proved. Honest weakness: bound is weak (`M₀ ≳ 216/C`);
  existing atlas already has `M = 2¹²3⁹`. The pricing that bites is
  not lookahead but gate slope: cheapest chart `G ≈ 3456z`, and
  front2 Theorem 1 says `G = o(z)` needs pre-gate orbit shrink to
  `o(t)` or `β`-cancellation at `Ω(log t)` length. So finite atlas
  + z-scale consumability needs shrink templates, i.e. ML-SHRINK
  false at every `τ` in a strong uniform form — which by front2 §6
  uniform-contraction reading is Collatz-strength.
- **Crossed**: slope/lookahead/density inequalities, cancellation
  dichotomy (written). **Still to prove**: composition; ML-SHRINK
  either direction; zero-gate atlas exclusion (explicitly not
  claimed in front2 — zero-gate leaves are outside the tame class).
- **Explanation vs premise**: shared explanation (integrality
  `αM ∈ ℤ` prices uniformity everywhere).
- **Mechanism vs rows**: mechanism; atlas density 0.754162 is rows.
- **Kill condition**: exhibit finite atlas with all charts
  `G(z) < Cz` for fixed `C` — equivalently uniform pre-gate shrink
  templates; or prove ML-SHRINK, killing shrink near `τ` and hence
  z-scale consumability on a neighbourhood of `τ` for any finite
  tame atlas.
- **First cheap test**: ML-SHRINK invariant preservation attempt:
  prove `ξ₂ ≤ −1 ∧ ξ₃ ≥ 1` preserved under `H`/`P` given validity
  side-conditions (`H`-valid min `α = 2`, `P`-valid min `α = 3/2`
  in capped data). One invariant lemma flips CI-8 and CI-4.
- **Leverage: 8**. **Verdict: proposed** (components written).

## CI-9 — Compactness duality clone: Lemma B witness ⟷ τ-obstruction shape

- **Source pyramids**: Lemma B blocker Lean (one direction:
  witness ⇒ no finite positive-gap refinement, all depths);
  front1 compactness written (both directions: finite atlas ⟺
  template near every `τ`); C011 dichotomy seed (unpaid-class tree:
  no infinite branch ⟺ uniform depth bound).
- **Bridge lemma (exact shape, clone)**: in each pyramid,
  `finite cover by clopen/affine leaves ⟺ no profinite obstruction
  point`, where obstruction point = Lemma B `ξ ∈ ℤ₂` (negative gaps),
  adapter `τ ∈ ℤ₂×ℤ₃` (no template near `τ`), atlas infinite branch
  `∈ ℤ₂` (unpaid at every depth). **Status per pyramid differs and
  does not transfer**: adapter ⟺ proved written; Lemma B ⇒ proved
  Lean, ⇐ (no finite refinement ⇒ witness exists) not in cited
  files — witness supply is computational census (M18: 1,338/1,338
  parents contain a mathematical subclass); atlas dichotomy is
  König's lemma shape, seed-asserted. Clone inherits the proof plan
  (compactness / nested cylinders), never the status.
- **Crossed**: adapter equivalence; Lemma B blocking direction.
  **Still to prove**: Lemma B converse (extract witness from
  refinement failure — would turn census into theorem); atlas
  branch exclusion; any identification of the three obstruction
  points with each other (CI-2/CI-10 say: not identified).
- **Explanation vs premise**: shared explanation at the level of
  proof architecture (finite-cover failure is always a profinite
  point); shared premise only at the level of objects.
- **Mechanism vs rows**: mechanism — it tells every finite-cover
  program exactly what its obstruction certificate must look like.
- **Kill condition**: a pyramid where leaves are not clopen/compact
  in the relevant topology (e.g. zero-gate templates with unbounded
  length are not a fixed clopen family — compactness fails there,
  which is why front2 excludes them).
- **First cheap test**: state Lemma B converse precisely and check
  against M18 data: does refinement failure at bounded depth already
  force a negative-gap cylinder prefix? Computational, exact.
- **Leverage: 7**. **Verdict: proved** (adapter ⟺ written; Lemma B ⇒
  Lean), converse/clone proposed.

## CI-10 — Residue-atlas refinement tree ↔ Lemma B / profinite branch

- **Source pyramid**: atlas splitting 54 → 426 (density factor
  `71/72` per 3 bits at first split, seed C010); unpaid-class tree
  dichotomy C011/C106 (seed). Lemma B Lean blocker (CI-2).
- **Target obligation**: assembly by refinement terminates (426
  classes close) vs infinite unpaid branch.
- **Bridge lemma (proposed, exact)**: `refinement assembly
  terminates ⟺ ¬∃ ξ ∈ ℤ₂, ξ in an unpaid class at every depth`
  (König, finitely branching tree) — and the further claim "such
  `ξ` carries a Lemma B witness (negative gaps), hence Lemma B
  blocks assembly" is **killed as stated**: atlas leaves are
  paid-path certificates on residue classes, not `PositiveGapLeaf`
  objects (CI-2 leaf-class mismatch again, now on the residue side);
  an unpaid branch gives a 2-adic point, not prefix-gap data
  `2^c < 3^(oddCount c)` with forcing and `cyl_subset` into a named
  subclass. Density decay `71/72` per split is a clue, not a
  coalescence guarantee at every stage (C010's missing lemma).
- **Crossed**: splitting counts at first step (seed); blocker
  theorem (Lean). **Still to prove**: coalescence rule at every
  refinement stage; branch→witness extraction; assembly rule (CI-1).
- **Explanation vs premise**: shared premise (2-adic compactness);
  explanation would require branch = negative-gap point, unproved.
- **Mechanism vs rows**: mechanism if coalescence rule exists;
  426 rows otherwise.
- **Kill condition**: exhibit infinite unpaid branch computationally
  to depth `2^k` for large `k` with no coalescence — bounded depth
  is a clue, not a kill; exact kill is a branch invariant. Successor
  dies if paid-path leaves provably never restrict to positive-gap
  leaves (same test as CI-2, residue side).
- **First cheap test**: extend splitting two more levels
  (mod 98304) exactly; measure coalescence fraction vs `71/72`
  prediction. Deviation kills the density-decay heuristic cheaply.
- **Leverage: 8**. **Verdict: proposed** (dichotomy), Lemma B
  identification killed.

## CI-11 — MB1 contingency (222) ↔ StepOn Residual11 quantifier gap

- **Source pyramid**: M1 contingency computational 222/222 in-window,
  1722/1722 out-of-window; L3/L5 standalone Lean exit 0 standard
  axioms **conditional** on `hblock`/`hrep` hypotheses per survivor
  (SWING-RECONCILIATION §5; note BRIDGE-GRAPH correction: one L3
  file's Lean-checked claim lacks build log — cite only files with
  exit-0 record). CSV C001 leverage 10 survivor.
- **Target obligation**: StepOn Residual11, `∀ B ∈ S ∩ Residual11`
  (infinite, unboundedness itself unproved — CI-6).
- **Bridge lemma (proposed, exact)**: `∀ survivor j (incl. 180 with
  H_S = ∞), hblock(j) ∧ hrep1(j) ∧ hrep2(j) generated by one rule
  from j ⟹ Q(b(j))`, depth/representative may depend on `j`, no
  uniform clock; **and** the rule extends from census progressions
  to all `B ∈ S ∩ Residual11`. The second conjunct is the bridge;
  the first is MB1. Finite census (222) discharging a ∀-parent
  obligation without the extension rule is rows, however complete
  in-window. `H_S = ∞` for 180/222 means orbit rank payment cannot
  substitute: contingency is the only route for those, per source.
- **Crossed**: L3/L5 conditional glue (Lean, hypotheses named);
  census certificates (computational). **Still to prove**: uniform
  `hblock`/`hrep` generation rule; Lean finite-check form for
  `hblock` (ray table vendoring); extension beyond covered
  progressions (`Covered j = False` strict families already show
  discharge-in-form ≠ paid-in-substance, BRIDGE-GRAPH E18).
- **Explanation vs premise**: shared explanation if the generation
  rule is one mechanism (blocker-freeness + arm representatives);
  shared premise (L3 interval payment) already crossed.
- **Mechanism vs rows**: mechanism iff rule; 222 certificates are
  rows. Sven's filter verbatim: ∀-survivor rule, depth may depend
  on survivor, no uniform clock bound (uniform-clock shape already
  killed, C107).
- **Kill condition**: a survivor (in- or out-of-window) where
  `hblock` fails at every `N` or representatives provably absent
  from paid interval — separating-component certificate (CI-4/CI-5)
  at budget `b(j)`.
- **First cheap test**: out-of-window stress already done
  (1722/1722); next cheapest is one `hblock` Lean finite-check
  prototype for a single survivor (j=640 scoped in BRIDGE-GRAPH:
  needs 18,822-ray table as Lean literal + `drops` evaluation to
  `n*−1 = 53358`). Success = certificate form exists; failure =
  form, not math, is the blocker.
- **Leverage: 10**. **Verdict: proposed**.

---

## Counts and top leverage

- Bridges pinned: **11** (CI-1…CI-11), covering mandated (a)=CI-1,
  (b)=CI-2, (c)=CI-3, (d)=CI-4, (e)=CI-5, plus 6 real ones found
  (CI-6 anti-bridge, CI-7 S-ray, CI-8 pricing, CI-9 compactness
  clone, CI-10 refinement tree, CI-11 MB1 quantifier gap).
- Verdicts (one per bridge, 11 total): **proved 5** (CI-3
  extraction+direct-substitution kill, CI-5 subsumption, CI-6
  equivalence conditional on named inputs, CI-7 written modulo
  [S-DEF], CI-9 split by pyramid), **proposed 3** (CI-8, CI-10,
  CI-11), **killed as stated 3** (CI-1 naive supply, CI-2 naive
  leaf identification, CI-4 object identification). Sub-kills
  inside proved/proposed bridges: CI-5 converse, CI-10
  branch=witness. Every kill carries a sharpened proposed
  successor; no successor inherits the killed form's status.
- Certification ceiling of the family: Lean exit 0 standard axioms
  for O8Pin, PaidGateGlue, LemmaB blocker, DeepSeam; written for
  front1/front2/front3 consequences, payment check, S-ray;
  computational for atlas union, SWING counts, ML-SHRINK capped,
  census 222. Residue-atlas 426 status seed-asserted only.
- **Top leverage**: CI-6 and CI-11 (10). CI-6 already flipped the
  adapter program — every chart now owes a consuming stage
  `B₀ > G(z)` with pinned `Rel`, or is path-existence only. CI-11
  is the live flip candidate: one uniform `hblock`/`hrep`
  generation rule + extension beyond census progressions discharges
  StepOn's in-window obligation including the 180 `H_S = ∞`
  survivors no orbit payment can reach. Next tier: CI-4 uniformity
  bridge (9) — complexity blow-up at `τ` vs finite atlas is the
  exact cover-all residual; CI-3/CI-8/CI-10 (8). Cheapest decisive
  tests queued: CI-2 one-chart leaf extraction, CI-4 atlas∩
  τ-neighbourhood density/length growth, CI-5 two-gate budget-`b`
  search on 222, CI-8 ML-SHRINK invariant preservation.
# Family 2 — Sidon internal bridges (Erdős #30)

Doctrine: pyramid→bridge→clone; **the clone inherits the proof plan, never the
proof status**. A proposed bridge is not a result. Every bridge below lists
source theorem + certification level (Lean / written / computational), target
obligation, bridge lemma with exact quantifiers, crossed vs to-prove,
explanation vs premise, mechanism vs rows, kill condition, cheap test,
leverage 1–10, and verdict (proved / proposed / killed).

## Standing corrections (binding on every bridge)

- **Source chain for 2√2/3 ≈ 0.9428090415:** CHO 0.98183 (Acta Math. Hungar.
  2025) is the last refereed record; Hou–Zhao 0.9435 is arXiv, unrefereed;
  Umaru Palomar 000029 (2√2/3, symmetric framework) is Lean-verified, not
  peer-reviewed. "Floor" below means the symmetric-framework floor, not a
  proved floor for Erdős #30.
- **Lower side:** $C^*\ge 0$ is limsup-only (Singer subsequence); all-$N$
  $F(N)\ge\sqrt N-O(N^{21/80})$ (BHP), liminf coefficient unbounded below.
  No lower-bound squeeze on any $\varepsilon$ below; equally, no bridge may
  borrow a liminf statement.
- **Quadrant, not tradeoff curve:** in profile class $\mathcal P$,
  $\eta_N=d_N+(v_N-\mathrm{budget})+e_N$, $\mathrm{budget}=1-2\sqrt2/3$,
  both summands asymptotically $\ge0$; corner $(0,\mathrm{budget})$,
  corner stability $\eta_N\to0\iff d_N\to0$ and $v_N\to\mathrm{budget}$
  jointly. Level planes $\eta=\mathrm{const}$ trade within the quadrant;
  there is **no max-share condition** and no first-order tradeoff to exploit.
- **JCO update (attack wave Front D):** under $\mathcal P$ with fixed parent,
  JCO $\equiv$ scalar ML$_{\bar K}$ with the **same constant**; strictly-weaker
  is false as pinned. JCO's only advantage is pricing $G-\tau-L_0$. Abstract
  separation without (P1) exists but is unrealizable in $\mathcal P$.
- **Model B update (attack wave Front A):** model B $\Rightarrow$ Sidon bound
  is **proved at written level**; Lean covers scalar/index interface only;
  certificate existence is untouched.

Notation (boxcar pin): $H=\lfloor N^{3/4}\rfloor$, $d_N=N^{1/4}D_N$,
$v_N=(N^{1/4}/2)V_N$, $c_N=(k_N-\sqrt N)/N^{1/4}$, $\eta_N=2\sqrt2/3-c_N$,
$\mathcal P$ = (P0) bounded $c_N$, (P1) both endpoint measures $\to\frac12dU$
at scale $\sqrt2N^{3/4}$, (P2) middle uniformity. $\mathcal P$ nonemptiness is
open; ML/OWN $\delta$ is the single flipping lemma inside $\mathcal P$.

---

## S1. (a) Finite tradeoff identity ↔ ML/OWN/JCO profile input

- **Source + certification:** `SidonFiniteTradeoff.lean` (erdos-30 PR #13,
  commit `5a5d459`): `pairMoment + missingMoment = weightTotal`, Lean exit 0,
  standard axioms, zero sorry; collision term is a quantitative non-Sidon
  certificate with **no Sidon hypothesis**. JCO $\equiv$ ML$_{\bar K}$ same
  constant: proved-written (Front D) + Lean scalar (`JcoScalar.lean`).
- **Target obligation:** ML/OWN: $\exists\delta>0$ such that every
  $(A_N)\in\mathcal P$ has $\liminf d_N\ge\delta$ (boxcar), equivalently
  ML$_{\bar K}$ for the combined-certificate kernel.
- **Bridge lemma (exact):** *For every fixed kernel $\bar K$ arising from a
  model-B parent, there exist finite weights $w^{(N)}_d\ge0$ and a scale
  $s_N=\Theta(N^{1/2})$ such that for every Sidon $A\subseteq[1,N]$ with
  bounded $c_N$,
  $d_N^{(\bar K)}(A)=s_N^{-1}\mathrm{missingMoment}_w(A)+o(1)$ and
  $s_N^{-1}\mathrm{weightTotal}_w\to W_{\bar K}<\infty$; hence
  ML$_{\bar K}(\delta)\iff$ every $(A_N)\in\mathcal P$ has
  $\limsup s_N^{-1}\mathrm{pairMoment}_w(A_N)\le W_{\bar K}-\delta$.*
- **Crossed:** finite identity and collision certificate (Lean); JCO = ML, so
  no correlational discount is available to add. **To-prove:** weight choice
  matching $C_{\bar K}$ (or boxcar $C(d)=\frac1H(1-d/H)$), endpoint/bulk
  decomposition of pairMoment on $\mathcal P$, uniformity of $o(1)$ over
  $\mathcal P$, and then the actual pairMoment upper bound — which *is* ML.
- **Explanation vs premise:** identity is accounting (premise), not
  explanation. It becomes mechanism only if pairMoment is bounded above by a
  joint-ownership relation count; otherwise it re-labels $d_N$.
- **Mechanism vs rows:** mechanism-shaped interface, zero rows crossed toward
  $\delta$ by itself.
- **Kill condition:** weights matching $C_{\bar K}$ force
  $s_N^{-1}\mathrm{pairMoment}\to W_{\bar K}$ on some $\mathcal P$ family
  (first-moment saturation, cf. $\lambda\equiv0$, S8), i.e. the identity's
  two sides saturate simultaneously and no $\delta$ is extractable.
- **Cheap test:** evaluate scaled pairMoment/missingMoment on Singer/Bose–
  Chowla translates, the $D=0$ anti-profile, and Fang samples; check the
  $o(1)$ identification and where pairMoment sits vs $W$.
- **Leverage:** 9. **Verdict: proposed** (identity proved; profile bridge and
  $\delta$ open).

## S2. (b) Classification quadrant/stability ↔ combined-certificate H2 ($\kappa_1$)

- **Source + certification:** Theorem C (quadrant corner
  $(0,\mathrm{budget})$, V-LSC $\liminf v_N\ge\mathrm{budget}$,
  $\lambda(\sigma)\equiv0$, stability): proved-written
  (`leapfrog2/front1-classification/CLASSIFICATION.md`) + Lean scalar
  (`ParetoScalar.lean`, exit 0). Combined bridge lemma H1/H2/H3: design,
  conditional (`front2-combined-certificate/COMBINED-CERTIFICATE.md`).
- **Target obligation:** H2 quantitative dichotomy with explicit
  $\kappa_1>0$, feeding $\varepsilon=\frac12\min\{\kappa_1,\,
  G-\tau-L_0+\delta\}$.
- **Bridge lemma (exact):** *There exist $\kappa_1>0$ and a modulus
  $\omega(\eta)\to0$ such that for every Sidon sequence $(A_N)$ with
  $\limsup c_N>2\sqrt2/3-\kappa_1$, some subsequence lies in $\mathcal P$
  (profile-tight) with (P1)/(P2) errors $\le\omega(\eta_N)$; equivalently
  every non-profile-tight sequence has
  $c_N\le2\sqrt2/3-\kappa_1+o(1)$ via $V$-excess over budget.*
- **Crossed:** inside $\mathcal P$, quadrant + stability with
  family-dependent $o(1)$; V-LSC from (P1) alone by Fatou. **To-prove:**
  quantitative modulus (QINV), exclusion of exotic saturators (single
  interior cluster $\alpha=1$; asymmetric endpoints
  $\alpha_L^2+\alpha_R^2=1$, $\alpha_L\ne1/\sqrt2$) with a rate. Scope audit
  B′ itself has conflicting source status (written-established vs open
  pending hypothesis audit); Theorem C does not depend on it, the
  $\varepsilon$ corollary does.
- **Explanation vs premise:** quadrant/stability is explanation inside
  $\mathcal P$ (why both currencies must vanish jointly); H2 is a premise
  about everything outside $\mathcal P$.
- **Mechanism vs rows:** mechanism (uniform modulus), not case rows.
- **Kill condition:** a sequence $c_N\to2\sqrt2/3$ with no profile-tight
  subsequence — asymmetric endpoints or interior cluster saturating — or
  $v_N\le\mathrm{budget}-\kappa$ infinitely often while $c_N$ stays near
  floor outside $\mathcal P$.
- **Cheap test:** hypothesis-by-hypothesis audit of the boundary-renewal +
  uniform-bulk inverse theorems against "$c_N\to$ floor" alone; attempt an
  asymmetric-endpoint construction and measure $c_N,v_N$.
- **Leverage:** 8. **Verdict: proposed** (qualitative shadow written;
  $\kappa_1$ not extracted).

## S3. (c) Renewal tightness ↔ V-budget exact

- **Source + certification:** $I(a)=\int_0^\infty(\varphi_a-1)^2
  =\frac1{4a}-\frac23+\frac a2$ for $0<a<1$; $I=I(1/\sqrt2)=1/\sqrt2-2/3$;
  proved-written (`inverse-path/renewal-tightness/RENEWAL-TIGHTNESS.md`,
  exponential decay of renewal profile cited as input) + Lean scalar step
  exit 0, standard axioms.
- **Target obligation:** V-LSC budget value in Theorem C clause 2 and the
  claim "V supplies no slack at saturation."
- **Bridge lemma (exact):** *For every $(A_N)\in\mathcal P$,
  $\liminf v_N\ge\sqrt2\,I=1-2\sqrt2/3=\mathrm{budget}$, and along any
  sequence with $c_N\to2\sqrt2/3$ the endpoint V-term tends to exactly
  budget, forcing $N^{1/4}D\to0$ and bulk-$V\to0$ via the three-defect
  identity.*
- **Crossed:** the integral, the $e^a$ cancellation, $\sqrt2I=\mathrm{budget}$
  exactly; Fatou step V-LSC. **To-prove:** nothing for the endpoint budget
  given (P1) + V-tightness input; a general-kernel analogue must be re-pinned
  (boxcar $B\equiv0$ does not transfer).
- **Explanation vs premise:** genuine explanation — the ODE for $I(a)$ shows
  *why* V is exactly tight, removing V permanently as a slack source and
  collapsing saturation onto the D-term.
- **Mechanism vs rows:** mechanism; one identity closes a whole channel.
- **Kill condition:** would require (P1) profile parameter $a\ne1/\sqrt2$ at
  saturation, changing $I(a)$; excluded by the pinned profile, so the bridge
  stands or falls with (P1) pinning, not with the integral.
- **Cheap test:** numeric $I(a)$ vs formula on a grid (already consistent at
  $10^{-7}$ before proof); verify $a$ from endpoint mass $1/\sqrt2$.
- **Leverage:** 7. **Verdict: proved** (written + Lean scalar; profile input
  as stated).

## S4. (d) Asymmetric $e$-profile ↔ endpoint renewal density ($L_0$ vs $G$ shape)

- **Source + certification:** Loss determinism: proved-written (Front D §2)
  under block pin (B) + $\mathcal P$ nonempty. Pricing $L_0$ estimates:
  computational, float (`attack-2147/frontB-pricing/`, 12 candidates).
- **Target obligation:** combined-certificate inequality
  $G-\tau-L_0+\delta_{\mathrm{ML},\bar K}>0$ with $L_0$ the true profile
  charge, not an avoidable-peak discount.
- **Bridge lemma (exact):** *Assume (B) (fixed finite blocks
  $\alpha_qN^{3/4}+o(N^{3/4})$, $e_q$ charged per block) and
  $\mathcal P\ne\emptyset$. Then for every $(A_N)\in\mathcal P$,
  $\mathrm{Loss}_N(A_N,e)\to L^*(e)
  =\frac{2}{\sqrt2}\sum_q e_q\,[U(\beta_{q+1})-U(\beta_q)]$,
  $\beta_q=\alpha_q/\sqrt2$, $U(0):=1$ (atom included); hence
  $L_0(e)=L^*(e)$ and the combined route wins iff some parent sequence has
  $\liminf_j[G_j-\tau_j-L^*(e^{(j)})]>-\delta_{\mathrm{ML},\bar K}$.*
  Price consequence: endpoint mass **cannot avoid the $e$-peak** — a peak
  block of positive profile width carries fixed positive mass
  $([U(\beta_{q+1})-U(\beta_q)]/\sqrt2)N^{1/4}$ by (P1); $L_0$ is a fixed
  charge against $G$, and (K2) decorrelation kill collapses to failure of ML.
- **Crossed:** determinism and $L^*$ formula given (B); Front B float pricing
  (all 12 candidates $\mathrm{req}=\tau+\hat L_0-G>0$; best
  `m64_mix0.25`: $\gamma=0.954474$, $G=0.014288$, $\tau=0.011665$,
  $\hat L_0=0.002667$, $\mathrm{req}=4.33\times10^{-5}$ — near-miss, not a
  certificate). **To-prove:** (B) pinned inside H1 (block width,
  $H_N/N^{3/4}\to h$), identification $\hat L_0=L^*(e)$ under the price.py
  scaling $\kappa=\sqrt{\bar a/(2\bar b)}$, exact rational parent.
- **Explanation vs premise:** explanation of why JCO correlation was illusory
  (premise (P1) already fixes Loss); the remaining $G-\tau-L^*$ pricing is
  the real premise to discharge.
- **Mechanism vs rows:** mechanism (deterministic charge); Front B rows are
  evidence of shape, not proof.
- **Kill condition:** $\sup_{\text{parents}}[G-\tau-L^*(e)]\le
  -\delta_{\mathrm{ML},\bar K}$ (repair-sharp form:
  $L^*(e)\ge G-\tau+\delta^*$ for every parent), or $e$ concentrated where
  $U'$ is small only at the cost of $G$ collapsing.
- **Cheap test:** rationalize `m64_mix0.25`, verify covering exactly, compute
  $L^*(e)$ from the $U$-formula and compare with $\hat L_0$; re-run search
  optimizing $\mathrm{req}$, not $\gamma$ alone.
- **Leverage:** 9. **Verdict: proposed** (determinism proved-written;
  $L_0<G$ shape and exact parent open).

## S5. (e) Fang averaged obstruction ↔ JCO/ML correlation

- **Source + certification:** Fang averaged-constraint laws cap averaged-only
  proofs at coefficient $1/2$; endpoint-location ownership does not
  distinguish Fang samples from Bose–Chowla (all location statistics
  overlap); unique-ownership = collision count $C(A)$, i.e. Sidon itself.
  Exact/computational at endpoints, written-only for three-point law
  (`inverse-path/d-term/fang-stress-test/`).
- **Target obligation (as originally hoped):** a correlational/ownership
  statistic paying $\delta_{\mathrm{dir}}$ beyond scalar ML.
- **Bridge lemma that would be needed (exact):** *There exist a statistic
  $S$ depending only on averaged difference data
  ($\mathbb E R_A(d)$ caps) and/or owner-location labels, and $\delta>0$,
  such that every Sidon $(A_N)\in\mathcal P$ has
  $\liminf[d_N+S(A_N)]\ge\delta$ while $S$ is not already implied by
  $C(A)=0$.* **Refuted for both statistic classes:** Fang laws are
  averaged-feasible at coefficient $1/2$ with location profiles matching
  Sidon samples; and independently Front D shows the JCO correlation term
  $L_0-\mathrm{Loss}_N\to0$ on $\mathcal P$, so there is no correlation left
  for any statistic to harvest at fixed parent.
- **Crossed:** negative result — averaged/location channels carry no signal;
  Fang's missing-difference bound is opposite-direction at short scale
  (D-mass must live at $\sqrt N\ll d\lesssim N^{3/4}$, where Fang is silent).
  **To-prove (rescue only):** a genuinely joint, non-averaged statistic —
  OWN lag relations forcing a repeated difference — which is ML itself, not
  a Fang bridge.
- **Explanation vs premise:** Fang explains why the premise class is
  insufficient; it supplies no premise toward $\delta$.
- **Mechanism vs rows:** mechanism-level guardrail; kills a route class, not
  rows.
- **Kill condition:** already met for averaged-only and location-only $S$.
- **Cheap test:** any future proposed statistic must first separate Fang
  samples from matched Bose–Chowla translates; failure = dead on arrival.
- **Leverage:** 6 as guardrail, 0 as proof route. **Verdict: killed.**

## S6. (f) Model B implication ↔ certificate existence/pricing

- **Source + certification:** model B (two-sided covering (1L),(1R), $b>0$)
  $\Rightarrow F(N)\le\sqrt N+\sqrt{ab}\,N^{1/4}+O(1)$: proved-written
  (Front A), Lean scalar/index interface exit 0, exact-rational finite
  checks computational. Symmetrization failure (S7) is about converting
  certificates, now moot for validity.
- **Target obligation:** existence of exact model-B data with $ab<8/9$
  (equivalently $\gamma<2\sqrt2/3$), or its refutation.
- **Bridge lemma (exact):** *If there exist integers $m,L,R\ge1$,
  $\lambda_r\ge0$, $\sum_r\lambda_r=1$, kernels $p^{(r)}\ge0$,
  $\sum_ip^{(r)}_i=1$ (no symmetry), and $w^{L,(r)},w^{R,(r)}$ satisfying
  $\sum_r\lambda_rC_q(p^{(r)},w^{L,(r)})\ge1$ and
  $\sum_r\lambda_rC_q(\tilde p^{(r)},w^{R,(r)})\ge1$ for all $0\le q\le n$,
  with $ab<8/9$, then $F(N)\le\sqrt N+\gamma N^{1/4}+O(1)$,
  $\gamma=\sqrt{ab}<2\sqrt2/3$ — a uniform $\varepsilon=2\sqrt2/3-\gamma>0$
  with no ML/OWN input.*
- **Crossed:** validity direction (written); search space is the right
  feasible set (model A one-sided is spurious, $\inf\gamma=0$). Front B
  pricing: no candidate has $\gamma$ or QP-$\gamma$ below floor (min
  QP-$\gamma=0.942906>0.942809$), all $\mathrm{req}>0$ — computational
  near-miss only. **To-prove:** existence, or ML-REPAIR (asymmetry never
  beats symmetric optimum at finite parameters) / ML-DUAL ($ab\ge8/9$ for
  all model-B data via one dual vector); exact rational certification of any
  float optimum.
- **Explanation vs premise:** implication is explanation (asymmetric
  certificates now speak about $F(N)$); existence is a bare premise.
- **Mechanism vs rows:** mechanism gate; Front B rows price the combined
  route (S4), they do not cross this bridge.
- **Kill condition:** ML-REPAIR or ML-DUAL proved — then asymmetric-alone
  cannot beat the floor and only the combined $G-\tau-L_0+\delta$ route
  (S4) remains.
- **Cheap test:** exact-rationalize best Front B parents, verify (1L),(1R),
  $ab$; scale $(m,L)$ search with $\mathrm{req}$ objective and report
  $G,\tau,L_0$, not just $\gamma$.
- **Leverage:** 10 if certificate exists (flips outcome outright, bypasses
  ML); evidence so far points the other way. **Verdict: proposed**
  (implication proved-written; existence open).

## S7. Symmetrization counterexample / bilinear covering ↔ H1 deficit charging

- **Source + certification:** covering is bilinear in (kernel, boundary);
  fixed-$\gamma$ feasible set non-convex, exact counterexample
  $p=(0,1)$, averaged covering $3/4<1$ (written, exact;
  `asymmetric-kernel/phase1-symmetrization.md`, erdos-30 PR #14 merged).
  Deficit identity $e_q\le[\sum_r\lambda_rC_q(\delta^{(r)},\omega^{(r)})]_+
  \le\sqrt{\Delta a\Delta b/2}$: exact algebra (combined-certificate §3).
- **Target obligation:** H1 relaxed interface:
  $c_N(A)\le\sqrt{\bar a\bar b}+\mathrm{Loss}_N(A,e)-d_N^{(\bar K)}(A)+o(1)$
  for every Sidon $A\subseteq[1,N]$, $o(1)$ depending on certificate only.
- **Bridge lemma (exact):** *For every feasible model-B parent with
  $\bar b>0$, symmetrized data $(\bar p,\bar w)$ and deficit profile
  $e_q=[1-\sum_r\lambda_rC_q(\bar p^{(r)},\bar w^{(r)})]_+$, H1 holds with
  $\mathrm{Loss}_N$ as in S4 and $d_N^{(\bar K)}$ the $\bar K$-weighted
  missing-difference mass; in particular $e\equiv0$ iff $\delta\equiv0$ or
  $\omega\equiv0$ subcases, where H1 collapses to symmetric Lemma 2.1.*
- **Crossed:** non-convexity mechanism, deficit identity, symmetrization
  subcases. **To-prove:** H1 itself — edit of Hou–Zhao proof charging
  covering deficit per boundary point + three-defect energy slack re-pinned
  for $\bar K$ (boxcar identity does not transfer), index bookkeeping both
  ends, block pin (B).
- **Explanation vs premise:** counterexample explains *where* asymmetry can
  live (joint kernel+boundary only); H1 is the unproved premise converting
  that opening into a bound.
- **Mechanism vs rows:** mechanism (bilinear cross term is the whole game).
- **Kill condition:** H1 fails in sign or scale (Loss charged at wrong order,
  or $-d_N^{(\bar K)}$ credit unavailable), or repair-sharp
  $L^*(e)\ge G-\tau+\delta^*$ for all parents.
- **Cheap test:** verify H1 numerically on exact Sidon instances (Singer,
  Bose–Chowla) for a priced parent: LHS $c_N$ vs RHS terms at several $N$.
- **Leverage:** 8. **Verdict: proposed.**

## S8. Lag frontier $\lambda(\sigma)\equiv0$ ↔ OWN/HIDE localization

- **Source + certification:** $\lambda(\sigma)=0$ for $\sigma\in(0,\sqrt2)$,
  missing-mass measures $m_N$ total $d_N+o(1)$, no escape to lag 0:
  proved-written (Theorem C clause 5; localization from bulk-budget input).
- **Target obligation:** OWN interface — finite lag relations at lags
  $d\asymp H$ forcing $\delta$, or HIDE:
  $\exists\theta\in(0,1),\delta'>0$ with
  $\liminf N^{-1/2}\#\{\text{missing }d:\theta H\le d\le(1-\theta)H\}\ge\delta'$
  on $\mathcal P$ (sufficient for ML, $\delta=\theta\delta'$).
- **Bridge lemma (exact):** *For every $(A_N)\in\mathcal P$,
  $\lim_{\varepsilon\to0}\limsup_N m_N([0,\varepsilon])=0$ and
  $m_N((0,\sqrt2])=d_N+o(1)$; hence ML/OWN $\delta>0$ iff missing mass
  $\Theta(1)$ in $d_N$ units is forced at lags bounded away from 0, and any
  OWN relation set $\mathcal R$ with lags in $[\theta,\sqrt2-\theta]$ paying
  $c\sqrt N$ missing count or forbidden-pattern density yields ML.*
- **Crossed:** first-moment packing route dead ($\lambda\equiv0$ is exactly
  its saturation); hiding near $\sigma=1$ (weight $1-d/H$ small) **not**
  excluded. **To-prove:** HIDE or OWN relations; both are ML-strength.
- **Explanation vs premise:** $\lambda\equiv0$ explains why no first-moment
  argument can pay; HIDE/OWN remain premises.
- **Mechanism vs rows:** mechanism (localizes where the flipping lemma must
  act: joint relations at lag $\asymp H$, not short gaps — consistent with
  Fang silence at that scale, S5).
- **Kill condition:** $\mathcal P$ family with missing mass concentrating at
  $\sigma\to1$ and $d_N\to0$ — that falsifies ML itself; or OWN relations
  shown to be T1–T3 relabelings of the Sidon definition (zero content).
- **Cheap test:** lag-resolved missing-mass histograms for candidate
  near-extremal families; check mass near $\sigma=1$ vs band $[\theta,1-\theta]$.
- **Leverage:** 7. **Verdict: proposed** ($\lambda\equiv0$ proved-written;
  HIDE/OWN open).

## S9. Cyclic-lift exclusion ↔ ML falsifier class / near-cyclic stability

- **Source + certification:** cyclic lifts have $\liminf d_N\ge1/2$,
  $\limsup c_N\le2\sqrt2/3-1/2$ (Theorem C clause 6; input cyclic lemma +
  V-LSC, scalar step Lean).
- **Target obligation:** restrict ML falsifiers: any $(A_N)\in\mathcal P$
  with $d_N\to0$ is genuinely non-cyclic; stability version would widen the
  excluded class.
- **Bridge lemma (exact):** *There exists a modulus $\omega(t)\to0$ such
  that for every $(A_N)\in\mathcal P$ within edit distance $tN^{1/4}$ of a
  cyclic lift (same $N$, symmetric difference $\le tN^{1/4}$),
  $\liminf d_N\ge1/2-\omega(t)$; in particular $d_N\to0$ forces distance
  $\ge t_0N^{1/4}$ from every cyclic lift for some fixed $t_0>0$.*
- **Crossed:** exact cyclic case ($t=0$). **To-prove:** stability modulus;
  definition of distance compatible with (P1) profile.
- **Explanation vs premise:** explanation of one excluded sub-corner;
  stability is a premise that would clone the exclusion to a neighbourhood.
- **Mechanism vs rows:** mechanism if modulus exists; currently one row
  (exact lifts).
- **Kill condition:** near-cyclic family in $\mathcal P$ with $d_N\to0$ at
  edit distance $o(N^{1/4})$ — stability false, falsifier search reopens
  near Singer-type constructions.
- **Cheap test:** perturb Singer lifts by $tN^{1/4}$ swaps, measure $d_N$ vs
  $t$ scaling.
- **Leverage:** 6. **Verdict: proposed** (exact-lift clause proved as input;
  stability open).

## S10. Bulk budget $\sum\alpha_i^2\le1$ ↔ asymmetric-endpoint exclusion (H2 mechanism)

- **Source + certification:** disjoint thin clusters satisfy
  $\sum_i\alpha_i^2\le1$ (finite deletion inequality, boxcar convolution +
  Cauchy–Schwarz, written input); endpoint clusters saturate
  $1/2+1/2=1$ in $\mathcal P$ (Theorem C clause 1, input).
- **Target obligation:** quantitative exclusion of asymmetric endpoints
  $\alpha_L^2+\alpha_R^2=1$, $\alpha_L\ne1/\sqrt2$, as H2's mechanism (S2).
- **Bridge lemma (exact):** *There exists $\kappa(\alpha_L,\alpha_R)>0$,
  continuous with $\kappa=0$ iff $\alpha_L=\alpha_R=1/\sqrt2$, such that
  every Sidon sequence with endpoint cluster masses
  $(\alpha_L+o(1))N^{1/4}$, $(\alpha_R+o(1))N^{1/4}$ in $o(N^{3/4})$ strips
  and $\alpha_L^2+\alpha_R^2\le1$ has
  $\limsup c_N\le2\sqrt2/3-\kappa(\alpha_L,\alpha_R)$, via $V$-excess
  $v_N-\mathrm{budget}\ge\kappa$ computed from $I(a)$ at the two endpoint
  parameters.*
- **Crossed:** budget inequality and saturation at symmetric point; $I(a)$
  formula (S3) prices each endpoint. **To-prove:** $V$-excess as explicit
  function of $(\alpha_L,\alpha_R)$ off the symmetric point, uniformity,
  middle/transition control without assuming (P2).
- **Explanation vs premise:** candidate explanation for *why* H2 holds
  (asymmetry pays V-excess through $I(a)$ curvature); until computed, H2
  remains premise.
- **Mechanism vs rows:** mechanism — this is the concrete route to
  $\kappa_1$ in S2.
- **Kill condition:** asymmetric-endpoint family with $c_N\to2\sqrt2/3$ and
  $v_N\to\mathrm{budget}$ — i.e. $I(a)$ pricing does not penalize asymmetry
  once both ends and bulk are accounted.
- **Cheap test:** compute candidate $\kappa(\alpha_L,\alpha_R)$ from $I(a)$
  analytically/numerically; check minimum at symmetric point and curvature.
- **Leverage:** 8. **Verdict: proposed.**

## S11. Kernel comparability: boxcar ML ↔ ML$_{\bar K}$ (JCO's kernel)

- **Source + certification:** gap flagged in Front D §1: JCO $\equiv$
  ML$_{\bar K}$ is **not** boxcar ML of classification; no implication
  established. Boxcar ML is what Theorem C\* needs; ML$_{\bar K}$ is what
  H3/combined certificate needs.
- **Target obligation:** transfer $\delta$ between kernels so S1/S4/S7 feed
  Theorem C\* and vice versa.
- **Bridge lemma (exact):** *For every fixed parent kernel $\bar K$ there
  exist $0<c_1\le c_2<\infty$ and $N_0$ such that for all $N\ge N_0$, all
  Sidon $A\subseteq[1,N]$ with bounded $c_N$,
  $c_1d_N^{\mathrm{box}}(A)-o(1)\le d_N^{(\bar K)}(A)
  \le c_2d_N^{\mathrm{box}}(A)+o(1)$; hence
  ML$_{\bar K}(\delta)\Rightarrow$ boxcar ML$(\delta/c_2)$ and
  boxcar ML$(\delta)\Rightarrow$ ML$_{\bar K}(c_1\delta)$ on $\mathcal P$.*
- **Crossed:** nothing — this is a pure gap, currently papered over by
  using "$d_N$" for both. **To-prove:** pointwise/asymptotic comparison
  $C_{\bar K}(d)$ vs $C_{\mathrm{box}}(d)$ over lag ranges, especially
  $\sigma\approx1$ where missing mass may hide (S8) and where kernel
  supports ($H_{\bar K}$ vs $H$) may mismatch.
- **Explanation vs premise:** premise, but load-bearing: without it the
  combined certificate and classification pyramids are not actually bridged.
- **Mechanism vs rows:** mechanism (uniform comparability), or its failure
  localizes exactly where a falsifier hides.
- **Kill condition:** ratio $C_{\bar K}(d)/C_{\mathrm{box}}(d)\to0$ on a lag
  band carrying $\Theta(1)$ missing mass for some $\mathcal P$ family —
  then ML$_{\bar K}$ can hold while boxcar ML fails (or conversely), and
  the two $\delta$'s decouple.
- **Cheap test:** plot ratio $C_{\bar K}/C_{\mathrm{box}}$ vs $\sigma=d/H$
  for Front B priced parents; check support and minimum ratio on
  $[\theta,\sqrt2]$.
- **Leverage:** 9. **Verdict: proposed.**

## S12. $\mathcal P$ nonemptiness ↔ ML vacuity / B′ dichotomy

- **Source + certification:** $\mathcal P$ nonemptiness open (classification
  §1); if $\mathcal P=\emptyset$, ML/JCO hold vacuously for every $\delta$
  but $L_0$ as sup over empty set is ill-formed (Front D corollary 5);
  endpoint profiles at both ends are realizable in a real Sidon set
  (low-digit placement, written input), middle fill is the open part.
- **Target obligation:** decide which horn carries the $\varepsilon$:
  emptiness + B′, or nonempty $\mathcal P$ + ML/OWN $\delta$.
- **Bridge lemma (exact):** *Exactly one of: (i) $\mathcal P=\emptyset$ and
  B′ holds (every $c_N\to2\sqrt2/3$ sequence has a $\mathcal P$
  subsequence), in which case no floor-approaching sequence exists and
  $\exists\varepsilon>0$ with $|A|\le\sqrt N+(2\sqrt2/3-\varepsilon)N^{1/4}$
  for all large $N$; or (ii) $\mathcal P\ne\emptyset$, in which case
  $\varepsilon>0$ via this route iff ML/OWN $\delta>0$ (S1) plus B′.
  In case (ii) every ML falsifier additionally fills the middle to nearly
  $\sqrt N$ points without reusing endpoint-spent differences.*
- **Crossed:** dichotomy logic; endpoint realizability. **To-prove:**
  nonemptiness (construction: endpoints + middle fill) or emptiness;
  B′ audit (S2).
- **Explanation vs premise:** explanation of where the difficulty lives
  (middle fill vs corner exclusion); either resolution is a premise for
  $\varepsilon$.
- **Mechanism vs rows:** mechanism — joint cluster budget already forbids a
  third comparable cluster, so construction must be genuinely diffuse in
  the middle.
- **Kill condition:** construction of $(A_N)\in\mathcal P$ with $d_N\to0$
  kills ML and this whole route (but proves nonemptiness); proof of
  $\mathcal P=\emptyset$ without B′ leaves exotic saturators untouched.
- **Cheap test:** attempt explicit middle-fill construction at moderate $N$
  with endpoint clusters imposed; measure achievable $c_N,d_N,v_N$ vs corner.
- **Leverage:** 7. **Verdict: proposed.**

---

## Counts and top leverage

- **Bridges:** 12 total — **1 proved** (S3 renewal↔V-budget), **10 proposed**
  (S1, S2, S4, S6, S7, S8, S9, S10, S11, S12), **1 killed** (S5
  Fang/averaged-location correlation). Sub-parts proved inside proposed
  bridges (finite identity S1, Loss determinism S4, model-B implication S6,
  $\lambda\equiv0$ S8, cyclic clause S9) do **not** upgrade their verdicts:
  clone inherits plan, never status.
- **Top leverage:** S6 certificate existence (10 — bypasses ML entirely if
  $ab<8/9$ data exists; ML-REPAIR/ML-DUAL is its kill), then S1 finite
  tradeoff→ML interface, S4 $e$-profile pricing ($G-\tau-L^*+\delta>0$,
  Front B best req $4.33\times10^{-5}$ float), and S11 kernel comparability
  (9 each — S11 is the cheapest and currently load-bearing gap between the
  classification and combined-certificate pyramids).
- **Single flipping lemma remains ML/OWN $\delta$** (now = ML$_{\bar K}$ via
  JCO≡ML, modulo S11); every proposed bridge either prices it (S4, S6, S7),
  localizes it (S8, S9, S12), scopes it (S2, S10), or interfaces it (S1,
  S11). No $\delta$, $\varepsilon$, or coefficient below $2\sqrt2/3$ is
  claimed anywhere above.
# Family 3 — Cross-problem bridges

Doctrine applied throughout: pyramid → bridge → clone; **the clone
inherits the proof plan, never the proof status**. Every bridge below
states source + certification, target obligation, the exact bridge
lemma with quantifiers, what crossed vs what is still to prove,
explanation vs shared premise, mechanism vs crossing rows, kill
condition, cheap test, leverage 1–10. **Proposed ≠ result.** The cross
slice was killed hardest in bridges-1000, so name collisions are
killed on sight: a shared word ("compactness", "budget", "short",
"cover", "determinant") is not a bridge. A bridge exists only when a
lemma stated in the target's own objects would discharge a named
target obligation, and its hypotheses are not the target obligation
restated.

Verdict classes: **proved** = the bridge lemma itself is proved
(abstractly or in both instantiations; this does *not* solve either
target); **proposed** = exact lemma stated, open, with a kill
condition; **killed** = correspondence false, direction reversed, or
restatement — do not reopen without new objects.

## Ledger (12 bridges: 2 proved, 5 proposed, 5 killed)

| ID | Bridge | Verdict | Leverage |
|---|---|---|---|
| X1 (a) | Collatz τ profinite compactness ↔ Sidon 𝒫 compactness | killed (mechanism); skeleton proved both sides | 2 |
| X2 (b) | Lemma B witness cylinder ↔ Sidon endpoint cluster / Σα²≤1 | killed | 1 |
| X3 (c) | GRH determinant budget ↔ Sidon D Gram encoding | proposed (Sidon-native encoding only); GRH clone killed | 6 |
| X4 (d) | C5 spread/selection ↔ atlas exact union 75.42% | killed for cover-all | 3 |
| X5 (e) | Landau criterion ↔ explicit-formula core | proposed (architecture / χ=1 normalization); killed for truncation/Bach | 4 |
| X6 (f₁) | Hardy finite subcover → Collatz atlas assembly, quantitative | proposed | 5 |
| X7 (f₂) | Hardy finite subcover → Sidon ε | killed | 1 |
| X8 (g) | Structured-subclass exclusion: S-ray AP ↔ cyclic/Singer Sidon | proved (template, both instances written) | 6 |
| X9 (j) | Inf-margin finite-refinement lemma: Hardy / Lemma B / atlas / Sidon | proved (abstract); instantiations open | 7 |
| X10 (k) | GRH centering identity ↔ Sidon three-defect identity | proposed | 3 |
| X11 (n) | Joint-vs-one-sided spurious optimum: Sidon JCO ↔ Collatz two arms | proposed | 4 |
| X12 (i) | E3/E4 summable budget ↔ O-8 gate budget | killed | 1 |

Top leverage: **X9** (one exact quantity — inf margin — prices Hardy,
Lemma B, atlas, and Sidon ε in the same units), then **X3** (only
cross bridge with a concrete, cheaply testable Sidon-native encoding)
and **X8** (only template already proved on both sides). Everything
else is architecture we already have or a name collision.

---

## X1 (a) Collatz τ profinite compactness ↔ Sidon 𝒫 compactness — KILLED as mechanism

**Source + certification.** Collatz: compactness equivalence in
`~/workspace/collatz/paid-gate-adapter/attack/front1-atlas/ATLAS-COVERALL.md`
§4 — written proof + exact computation (verifier exit 0), **not
Lean-checked**. Locus `X_C = {τ ∈ ℤ₂×ℤ₃ : τ₃ ≡ 1 (mod 3)}`, template
validity classes clopen (residue classes mod `2^p3^q`), gates
eventually `c < w`. Extended atlas exact union density `0.754162`
(568 classes, modulus `2¹²·3⁹`); smallest fully-uncovered cube
`t ≡ 1054 (mod 2592)`. ML-SHRINK at `τ = (−1,1)` open
(`front2-lowcost/LOWCOST.md` §6; exact computation, excursion cap
`α ≤ 4096`, frontier exhausted — bounded evidence, not proof).
Sidon: profile class 𝒫 (P0 bounded `c_N`; P1 vague convergence of
both endpoint measures to `ν = (1/2)dU` at scale `√2 N^{3/4}`; P2
middle uniformity) in
`~/workspace/inverse-path/leapfrog2/front1-classification/CLASSIFICATION.md`
— written proof (V-LSC, λ(σ)≡0, Pareto identity) + scalar Lean
(`ParetoScalar.lean`, exit 0, standard axioms); ML/OWN and B′ open,
nonemptiness of 𝒫 open. Topology dilemma in
`~/workspace/inverse-path/d-term/finite-compactness/FINITE-COMPACTNESS.md`:
defect `d_N` is not lower semicontinuous in any topology weak enough
for compactness of saturating sequences.

**Target obligations.** Collatz: template existence at every τ
(then finite atlas), or one τ with no nearby template ((ii)
obstruction); usability additionally gated on O-8. Sidon: ML/OWN
`∃δ>0 ∀(A_N)∈𝒫, liminf d_N ≥ δ`, plus B′ (every floor-approaching
sequence lies in 𝒫 after subsequence).

**Exact quantifier comparison — this is where the bridge dies.**

- Collatz: `(∀τ∈X_C ∃ template T ∃ clopen nbhd U∋τ, T valid on U,
  gates c<w) ⟺ (∃ finite atlas ∀ large t≡1 mod 3, t covered)`.
  Local property is **open** (a finite syntactic object, decidable
  validity class, explicit radius `2^{-p}3^{-q}`); compactness of a
  fixed space converts ∀-point to finite subcover. Obstruction is a
  **point**: `∃τ ∀ templates, invalid near τ`. `X_C` is nonempty and
  the candidate `τ=(−1,1)` is explicit.
- Sidon: `∃δ>0 ∀ families (A_N)∈𝒫, liminf_N d_N ≥ δ`. There is no
  fixed compact space of points, no neighbourhood of a family, no
  finite certificate at a family. The "local" statement is asymptotic
  along a sequence; the obstruction is a **sequence** with
  `d_N→0`, not a point. Uniformity over families follows from
  per-family positivity only by diagonal splicing (all 𝒫 families
  share the same profile limit ν, so splicing preserves P1/P2) —
  a diagonal argument over sequence space, not a finite subcover.
  𝒫 may be empty, making ML/OWN vacuous and shifting all content to
  B′; `X_C` has no such vacuity escape. The defect `d_N` does not
  descend to the Level-W limit (same weak limit, `d_N→0` or
  `d_N≥δ`), so there is no margin function on a compactification for
  compactness to minimize over.

**Crossed vs to-prove.** Crossed: only the abstract skeleton
"∀-point positivity + compactness/diagonal ⇒ uniformity", which both
sides already own independently. To-prove on each side is the entire
content (template at τ=(−1,1) / ML-SHRINK; ML/OWN + B′), and neither
side's proof technique touches the other's: clopen neighbourhoods and
gate slopes have no Sidon analogue; vague convergence, Fatou, and
renewal profiles have no Collatz analogue.

**Explanation vs premise / mechanism vs rows.** Shared premise
(accounting): both are uniformity statements. No shared explanation:
the Collatz uniformity is over a profinite space with open local
certificates; the Sidon uniformity is over sequences with a
non-LSC asymptotic defect. Zero rows cross.

**Kill condition.** Already triggered: any claimed correspondence
must exhibit a topology on 𝒫-families (or a compactification) in
which (i) saturating sequences have convergent subsequences, (ii)
`liminf d_N` is LSC, (iii) local certificates are open conditions.
Finite-compactness §3 shows (i)+(ii) fail jointly for the natural
candidates. Reopen only with such a topology in hand.

**Cheap test.** Done: the quantifier audit above. Any future
"compactness" proposal must first name the space, the topology, and
the margin function; absence of any one is the kill.

**Leverage 2.** Useful only as a discipline: it forces the Sidon side
to say "diagonal uniformity over sequences", not "finite subcover",
and the Collatz side to say "open local certificate", not "profile".

## X2 (b) Lemma B witness cylinder ↔ Sidon endpoint cluster / bulk budget — KILLED

**Source + certification.** Lemma B:
`lemmaB_witness_blocks_finite_refinement`, Lean-certified standalone
(core-only, exit 0, standard axioms, zero sorry;
`~/workspace/collatz/lemma-b-lean/`), draft PR Svyable/collatz #73,
no merge. Witness: 2-adic ξ in subclass S, nested cylinders
`base c mod 2^c`, prefix forcing, **negative gap
`2^c − 3^{oddCount c} < 0` for every `c ≥ 1`**; conclusion: no finite
refinement cover by positive-gap affine leaves at any depth,
quantified over all finite leaf lists. Witness supply per parent is
computational, not formalized. Sidon: bulk cluster budget — disjoint
thin clusters (diameter `o(N^{3/4})`) of sizes `α_i N^{1/4}` satisfy
`Σα_i² ≤ 1` (written input; boxcar convolution + Cauchy–Schwarz);
endpoint clusters `α = 1/√2` each saturate it (`1/2+1/2=1`), so a
third comparable cluster is impossible. Endpoint realizability
(written, verified): both endpoint profiles **can** coexist in an
actual Sidon set (low-digit placement, nudges `O(N^{5/8})=o(M)`).

**Target obligations.** Collatz: per-parent witness supply (one
valid `LemmaBWitness` per mathematical subclass). Sidon: ML/OWN —
the middle must fill without reusing endpoint-spent differences.

**Purported bridge lemma and why no exact form exists.** A bridge
would need maps `depth c ↦ cluster scale`, `oddCount c ↦ α`,
`sign(2^c−3^{o_c}) ↦ sign(Σα_i²−1)` such that negative gap at every
depth corresponds to budget saturation. None exists:
(i) **Direction reversed.** Lemma B witness is an *obstruction*
object: its existence blocks every finite refinement. Sidon endpoint
clusters are *realizable*: they coexist in genuine Sidon sets, and
saturation excludes only a third cluster, not the clusters
themselves. Cloning Lemma B's conclusion would assert endpoint
profiles cannot occur — refuted by endpoint realizability.
(ii) **Scales incompatible.** Cylinder density `2^{-c} → 0`; cluster
mass `αN^{1/4} → ∞`, with `α²` a normalized pair-difference count
(`Θ(√N)` differences / `√N`). Gap sign is an exponent-ratio condition
`o_c/c > log 2/log 3` along one nested chain; `Σα_i²≤1` is an L²
packing inequality over finitely many clusters at each N, no nesting,
no prefix forcing, no chain.
(iii) **Quantifiers differ.** Lemma B: `∃ξ ∀c≥1, gap_c(ξ)<0 ⟹
∀ finite leaf lists, not a cover`. Bulk budget: `∀N ∀ Sidon A_N
∀ disjoint thin clusters, Σα_i²≤1+o(1)`. The first is a single
limit point defeating all finite objects; the second is a uniform
inequality over finite objects with no limit point.

**Crossed vs to-prove.** Crossed: the accounting slogan "saturation
excludes one more object" (third cluster; positive-gap leaf). That
is premise, not explanation: L² budget vs exponent-ratio sign are
different mechanisms. Nothing to-prove is shared; witness supply and
ML/OWN are untouched by each other.

**Kill condition.** Triggered by endpoint realizability: the Sidon
side of the purported obstruction is constructible. Reopen only if a
Sidon object is found that, like ξ, defeats *every* finite
refinement of some precisely defined cover class — that object would
be a corner family in 𝒫, i.e. a falsifier of ML/OWN, not a bridge.

**Cheap test.** Done (realizability). **Leverage 1.**

## X3 (c) GRH determinant budget ↔ Sidon D Gram encoding — PROPOSED (Sidon-native only), priced exactly

**Source + certification.** GRH scan
(`~/workspace/grh-prose-scan/GRH-PROSE-SCAN.md`, candidate 3): A6/E5
completed Gram determinant nonzero, product-formula size bound after
finite-place index corrections, auxiliary completion paying for the
missing fraction, height budget `α + Σ h_ℓ log ℓ ≤ C`. Certification:
**prose, conditional, uncertified**; targeted reading only (roadmap,
headings, A6 statements via grep; B/C/D/E bodies not read). The theta-lift
Gram determinant is not a difference-set determinant; no encoding of
Sidon data exists in the prose. Sidon target: ML/OWN as in X1;
`d_N = N^{1/4}D_N`, corner `(d,v)=(0,budget)`,
`budget = 1−2√2/3`, `η_N = d_N + (v_N−budget) + o(1)`.

**Exact bridge lemma (the price).** A determinant encoding that
discharges ML/OWN must supply, for every `A∈𝒫` and all large N,
vectors constructed **from A alone** (difference/ownership data, not
from `d_N`) with Gram matrix `G_N(A)`, dimension `m_N`, such that:

1. **Integrality/nondegeneracy:** `det G_N(A) ∈ ℤ`, `det G_N(A) ≠ 0`,
   hence `log|det G_N(A)| ≥ 0` after the chosen normalization.
2. **Profile upper bound:** `log|det G_N(A)| ≤ √N·(η_N − δ₀) + o(√N)`
   for some fixed `δ₀>0`, proved from (P0)–(P2) + Sidon alone.
3. **Naturality:** entries of `G_N(A)` are explicit functions of A's
   pair correlations; neither bound may invoke ML/OWN, `d_N≥δ`, or
   corner exclusion.

Then `η_N→0` forces `det→0`, contradicting (1); hence
`liminf η_N ≥ δ₀`, and by the Pareto identity ML/OWN follows with
`δ=δ₀` (modulo B′ for the ε corollary). **Scale pricing:** the
deficit must be `Ω(√N)` in `log det`. If `m_N ≍ √N` (short-lag
vectors), that is `O(1)` average log-eigenvalue deficit per dimension
— plausible scale. If `m_N ≍ H = N^{3/4}`, need `Ω(N^{-1/4})` per
dimension. If `m_N ≍ N`, need only `Ω(N^{-1/2})` per dimension but
the normalization in (1) must then survive division by the trivial
scale (see autocorrelation test below, where the integrality gap
after normalization is `~N log N`, swamping `√N`).

**Restatement check — what extra is needed.** Without (3), the
encoding is **exactly ML/OWN restated**: given ML/OWN with constant
δ, the fake 1×1 Gram `G = [2^{⌊√N(d_N−δ/2)⌋}]` satisfies (1) and
(2); conversely (1)+(2) prove ML/OWN. So abstract existence of a
determinant budget ⟺ ML/OWN, zero gain. The entire content is (3)
plus nondegeneracy: a natural family whose determinant is *forced*
small near the corner by profile geometry and *forced* integral by
arithmetic. The GRH prose supplies neither the family nor either
bound for Sidon data; its size-vs-divisibility mechanism (p-adic
divisibility at inert primes vs archimedean size) has no Sidon
counterpart — Sidon differences have no inert primes. **The GRH
clone is killed; only a Sidon-native encoding is proposed.**

**Concrete candidate + cheap test.** Cyclic autocorrelation:
`R_A` = Gram of translates of `1_A` in `ℓ²(ℤ_M)`, entries
`r(d)=#{(x,x+d)∈A²} ∈ {0,1}` for `d≠0` (Sidon), `r(0)=k`;
eigenvalues `|Â(ξ)|²`, `det R_A ∈ ℤ`. Missing short differences are
zeros of `r` on `(0,H)` — D is literally the weighted zero pattern
of the Gram's first row. Test numerically on Singer/Bose–Chowla/
Ruzsa sets (known `d≈0.17–0.26`): compute
`M^{-1}log det(R_A/k)` and its scaling in N. Kill criteria:
(a) `det R_A = 0` for some Sidon A (nondegeneracy fails — some
`|Â(ξ)|=0`); (b) normalized log-det deficit is `o(N^{-1/2})` per
dimension or uncorrelated with `d_N` across families (scale fails:
integrality gap `k^{-M}` is `exp(−Θ(N log N))`, so the encoding must
beat its own normalization by `Ω(√N)` in log-det, a relative
precision of `N^{-1/2}`); (c) upper bound (2) provable only via
`d_N` itself (naturality fails). Any one kills this candidate;
survival of all three at several N promotes it to a real target.

**Explanation vs premise / mechanism vs rows.** GRH side: shared
premise only (budget accounting). Sidon-native side: if the
autocorrelation determinant works, the mechanism is genuinely new
(spectral product vs missing-difference pattern) and crosses every
row of 𝒫 at once — that is why leverage is 6 despite the GRH source
contributing nothing but the accounting shape.

**Crossed:** budget shape, scale price `Ω(√N)`, restatement
equivalence. **To-prove:** everything in (1)–(3) for a natural family.

## X4 (d) C5 spread/selection ↔ atlas exact union 75.42% — KILLED for cover-all

**Source + certification.** GRH scan candidate 2: C5 §f02
spread/selection — near-isometry + HS second-moment bound
`T·Σ_s‖B*ρ(s)B‖²_HS ≤ |Γ|(1+ε)(dim S)²` ⟹ spread `3ε/2` ⟹ greedy
translates gain dimension geometrically; few translates near-span:
`dim Σ_{i∈I} im B_i ≥ (1−16ε)D`, `|I|·dim V ≤ (5/2)(1+log((16ε)⁻¹))D`.
Finite-dimensional part proved independently of arithmetic data
(prose; not Lean-checked by us; abstract lemma Lean-able). Atlas:
exact union density `0.754162`, uncovered `0.245838`, survivor cube
`t≡1054 (mod 2592)` (X1 certification).

**Exact encoding existence — the three conditions, priced.** An
encoding discharging cover-all must supply:
1. **Measure-faithfulness:** subspaces `V_i` with
   `dim Σ_{i∈I} V_i ≥ (1−16ε)D ⟹ μ(∪_{i∈I} C_i) ≥ 1−o(1)`, where
   `C_i` are chart classes in `X_C`, μ profinite measure. (The
   indicator encoding `V_i = span{1_{C_i}} ⊂ L²(ℤ/L)` *does* satisfy
   a form of this: uncovered residues support functions orthogonal to
   every indicator, so near-span at `(1−16ε)L` forces uncovered
   density `≤16ε`. Encoding existence is not the blocker.)
2. **Group-orbit form:** C5 hypotheses require the family to be
   translates `ρ(γ)B` of one operator under a group Γ. Atlas charts
   are **not** translates of one template class: 568 classes of
   varying moduli and shapes, and template validity is not
   translation-invariant in `X_C` (dynamics and gate slopes `α,β`
   depend on the actual `t`, not only its class). No Γ, no B.
3. **Exactness:** cover-all is density exactly 1 with empty survivor
   set. C5 concludes `(1−16ε)D` span for `ε>0` — at best uncovered
   density `≤16ε`, never 0. Beating the current atlas needs
   `ε < 0.245838/16 ≈ 0.0154`; proving cover-all needs `ε=0`, whose
   hypothesis is exact orthogonality of translates — i.e. already a
   partition of `X_C`, the conclusion assumed. Dimension gain ≠
   density cover, and near-span ≠ cover, exactly as the scan warned:
   "spanning translates ≠ chart cover-all" is a kill, not a slogan.

**Crossed vs to-prove.** Crossed: abstract Lean-able finite-dim
lemma (worth formalizing on its own merits, no current obligation).
To-prove for any atlas use: (2) in full — a group action making
chart classes an orbit with HS bound at `ε<0.0154`. That construction
would itself be most of cover-all.

**Cheap test / kill.** Attempt the subspace encoding for chart
classes mod 12288 (scan's test): check whether classes form few
translation orbits and compute HS overlaps. Expected kill:
dimension-vs-density mismatch and non-orbit structure. Even if the
test surprises, conclusion caps at density improvement, never
cover-all — cap the claim accordingly.

**Explanation vs premise.** Shared premise: "few pieces cover most of
the space". Mechanisms disjoint: spectral spread of translates vs
exact set union of congruence classes; a survivor refutes an atlas,
a dimension bound refutes nothing. **Leverage 3** (abstract lemma
only).

## X5 (e) Landau criterion ↔ explicit-formula core — PROPOSED architecture; KILLED for truncation/Bach

**Source + certification.** GRH scan candidate 1: A1 signed Landau
criterion + exact centering. Smoothed remainder `R_{d,q}(y)` with
exact centering constant `c_{d,q}`; identity
`R(y) = ∫₁^y E_q(t)/t² dt − c`; one-sided bound `R ≤ y^{β−1}`
eventually for every prime `d` in class ⟹ no L-zeros with
`Re > β`, via residue sign + Landau abscissa lemma
(Montgomery–Vaughan Lemma 15.1) or windowed pole exclusion.
Provenance classical; prose targeted-read (A1 pp.26–44), not
certified, but the lemma itself needs no Alpöge dependency.
Target: explicit-formula core — exponent-2 smoothed bound for
`χ≠1` proved and merged (PRs #1/#3, exit 0, standard axioms);
`Spec.lean` retains exactly 4 sorries: `explicitFormula_truncated`,
`smoothed_explicit_bound` (χ=1 case; χ=1 statement as pinned is
Lean-proved false, correction is Sven's decision),
`bach_lemma1_part3/4`. 820's analytic core and 855 sit downstream of
the same obligations.

**Direction audit — the pin.** Landau runs
`(prime remainder bound) ⟹ (zero-free region)`. The core's open
obligations run the **reverse**: `(GRH / zero location) ⟹ (explicit
formula, prime-sum bounds with explicit constants)`. Therefore:
- **Truncation:** Landau abscissa is qualitative (abscissa of
  convergence of a Mellin transform). It yields no `T`-truncation
  error, no zero-counting `N(T,χ)`, no rate. It cannot discharge
  `explicitFormula_truncated` in any normalization.
- **Bach constants:** no explicit constants anywhere in the
  criterion; `bach_lemma1_part3/4` need numeric bounds. Architecture
  only — and not even the same architecture (sign/abscissa vs
  contour shift + zero sum).
- **χ=1 / centering:** the one genuine adjacency. The centering
  constant `c_{d,q}` is exactly where the principal-character pole
  at `s=1` enters; the core's χ=1 smoothed bound is blocked on a
  false-as-stated Spec whose correction must pin the main term.
  Exact bridge lemma, proposed: *formalize the centering identity
  in core normalizations* — `∀ χ=1 case, ψ_smooth main term =
  (explicit pole contribution) + R(y)` with `R` matching the A1
  identity under the core's `ψ_smooth` definition — *and show the
  corrected χ=1 statement is the one this identity supports.*
  This informs Sven's correction decision; it does not prove the
  corrected bound, which still needs the ζ-side estimates (partly
  closed: (Rζ)+(Gζ) proved) plus the pole-term bookkeeping.

**Crossed vs to-prove.** Crossed: Mellin/residue machinery is
genuinely shared (adjacency, not name collision — same transforms,
same pole). To-prove: Landau abscissa / windowed pole exclusion in
Lean (check Mathlib first for abscissa API; absence = formalize
classical lemma, medium, self-contained), centering identity
statement-match against `ψ_smooth`, and — separately, uncrossed —
all of truncation and Bach.

**Kill condition.** Any claim that Landau discharges a named Spec
sorry other than informing the χ=1 correction is killed by the
direction audit. Reopen only with an implication
`Landau + centering ⟹ explicitFormula_truncated ∨ bach_*` written
with quantifiers; none is plausible.

**Cheap test.** Statement-match audit (one sitting): write Landau's
conclusion and each of the 4 Spec sorries side by side, mark
hypothesis/conclusion direction and where constants live; grep
Mathlib for Landau/abscissa. **Leverage 4** — a reusable classical
Lean lemma and a χ=1 normalization check; zero for Bach/truncation,
and zero as a GRH-import shortcut (publication gate: prose
conditional/uncertified, conclusion import blocked).

## X6 (f₁) Hardy finite subcover → Collatz atlas assembly (quantitative) — PROPOSED

**Source + certification.** Hardy matrix upper inequality
(`~/workspace/unsolved-math-lab/research/hardy-matrix-upper/`):
dimension-3 proved by exact continuous certification (repeated-value
slice + full certificate; exact BigInt replay scripts; **not Lean**,
no general upper-bound claim; rank ≤2 excluded in all dimensions,
counterexample needs rank ≥4 both sides). Method shape: compact
parameter box (normalized singular values), local certificates with
explicit margin on each box, finite subdivision/subcover —
**quantitative only**: the certificate is the finite list plus
margins, no uniformity beyond the box. Atlas target as in X1/X4.

**Exact bridge lemma (quantitative form).** Hardy clone for the atlas
= explicit Lebesgue number. Define radius function
`r(τ) = sup{2^{-p}3^{-q} : ∃ template valid on the (p,q)-cube at τ,
gates c<w}` (0 if none). Cover-all ⟺ `r(τ)>0 ∀τ` (X1 equivalence,
written). Hardy-style assembly needs the quantitative strengthening:
`∃ r₀>0 ∀τ∈X_C, r(τ) ≥ r₀`, from which atlas size and max modulus
are bounded explicitly (`≤` number of `(p,q)`-cubes at scale `r₀`).
Compactness alone gives a finite subcover with **no** bound on size
or modulus; `r(τ)` can a priori →0 approaching a bad τ, and
ML-SHRINK is precisely the question whether `r` (orbit-only shrink
version: `α*(τ)`) degenerates at `τ=(−1,1)`. Low-cost theorems bound
the other direction: shrink slope `α≤ε` forces lookahead modulus
`M ≥ 1/ε` and template count `≥ (1−δ)/(3ε)` (written,
`LOWCOST.md` Thms 2–3) — so a Hardy margin, if it exists, is
expensive exactly where shrink is demanded.

**Crossed vs to-prove.** Crossed: the assembly *form* (local
certificate + margin + finite subdivision = global certificate with
explicit size), and the warning that it is quantitative only.
To-prove: `inf_τ r(τ) > 0` with explicit `r₀` — strictly stronger
than cover-all, and false if ML-SHRINK's obstruction direction holds
for the shrink radius. Clone inherits plan, not status: Hardy's
margin is positive by explicit computation on a finite-dim box;
the atlas margin is an open profinite quantity.

**Kill condition.** ML-SHRINK proved (`α*((−1,1))=1`) kills the
shrink-radius version outright; a sequence `τ_k` with
`r(τ_k)→0` (templates exist but moduli blow up) kills the explicit
`r₀` while leaving cover-all alive — distinguish the two deaths.
**Cheap test:** track max modulus and survivor-cube scale as the
atlas grows (current: modulus `2¹²·3⁹`, survivor cube mod 2592);
if required modulus grows without bound near `(−1,1)` under targeted
search, `r₀` is dying. **Leverage 5:** it converts "finite atlas"
from an existence claim into a priced object (size, modulus,
margin), which is what any eventual certificate must report.

## X7 (f₂) Hardy finite subcover → Sidon ε — KILLED

**Source/target** as X6 / X1. Hardy needs: finite-dimensional compact
parameter space, margin function continuous (Lipschitz/interval
bounds), `min margin > 0` by compactness, finite boxes.
Sidon ε needs: `∃ε>0 ∀ large N ∀ Sidon A⊆[1,N],
|A| ≤ √N + (2√2/3−ε)N^{1/4}` — uniformity over all sets and all N,
no finite parameter box, and the margin (`liminf d_N` over 𝒫, or
`η_N` pointwise) has no continuous extension to any compactification
where saturating sequences converge (X1 topology dilemma; QINV —
explicit modulus `ω(η)` — is open and is exactly the missing
quantitative input). A Hardy subdivision of profile space would
certify margins at limit profiles that do not determine `d_N`:
two families, same Level-W limit, `d_N→0` vs `d_N≥δ`. Local
certificates at profiles therefore certify nothing about ε.
**Kill:** triggered by non-LSC of defect. Reopen only via QINV +
a topology satisfying X1's (i)–(iii); at that point the bridge is
X1/X9, not Hardy. **Leverage 1.** The quantitative-only nature of
Hardy certificates, correctly understood, is the warning label:
finite subcover gives explicit constants *inside* a compact box and
nothing outside it; Sidon ε is entirely "outside the box"
(`N→∞`, all A).

## X8 (g) Structured-subclass exclusion: S-ray AP ↔ cyclic/Singer Sidon — PROVED template

**Sources + certification.** Collatz S-ray (`ATLAS-COVERALL.md` §5,
written proof, [S-DEF] flag): `S` has density zero (18,822 rays,
parity-pattern bijection mod `2^M`, survival forces odd-step density
`≥0.62`, Chernoff), hence **no arithmetic progression is contained
in S**; sparse-gate loophole closed at every budget tier. Sidon:
cyclic lifts satisfy `liminf d_N ≥ 1/2` (written input), so
`limsup c_N ≤ floor − 1/2`; Singer-native lag rate `λ_S(σ)=σ`
gives `d → ∫₀¹(1−σ)σ dσ = 1/6` exactly (written; measured
`0.167–0.258`). Profile class has `λ(σ)≡0` on `(0,√2)` (proved,
CLASSIFICATION §5) — first moments balance pointwise, so the
structured exclusion does **not** extend to 𝒫 by the same count.

**Bridge lemma (template, proved in both instances).** *If a
subclass is defined by exact algebraic structure (AP containment;
cyclic lift; Singer construction) then an exact counting identity
for that structure (density; lag rate λ(σ)) yields a uniform
exclusion margin (`no AP ⊆ S`; `d≥1/2`; `d=1/6`), while the generic
class (all templates near τ; 𝒫) remains open because its counting
identity is exactly tight (`λ≡0`; gate classification leaves
congruence-only charts).* Quantifiers are per-instance and proved;
the clone plan is: **enumerate structured subclasses of the generic
class, kill each by its exact identity, and check the identity is
not tight before claiming progress on the generic class.**

**Crossed vs to-prove.** Crossed: the method and its boundary —
structured exclusion is real progress (closes loopholes: sparse
gates; cyclic falsifiers of ML/OWN) and simultaneously a warning
(the tight identity `λ≡0` marks where counting stops). To-prove:
any new structured subclass on either side (e.g. Bose–Chowla/Ruzsa
lag rates — measured `d≈0.22–0.26`, exact λ uncomputed; Collatz
structured τ other than `(−1,1)`). Mechanism, not rows: both sides
exclude by *identity*, not by search; but neither instance's
identity proves the other's — plan crosses, status does not.
**Kill condition** for any claimed extension: compute the subclass
identity; if tight (λ≡0 analogue), the extension is dead on
arrival. **Cheap test:** exact lag rate for one more algebraic
Sidon family. **Leverage 6** — the only cross template with proved
instances on both sides, and it correctly predicts its own failure
mode at the generic class.

## X9 (j) Inf-margin finite-refinement lemma — PROVED (abstract); the unifying price

**Statement.** Let `K` be compact, `m : K → ℝ` a margin function,
and local certificates given by nested neighbourhoods (boxes /
cylinders / clopen cubes) with diameter → 0, a certificate at scale
`s` around `x` existing iff margin at that scale is positive.
Then: **(i)** if `m` is continuous and `m(x)>0 ∀x`, then
`inf_K m > 0` and finitely many local certificates cover K, with
size bounded by the Lebesgue number (Hardy form, X6);
**(ii)** if `∃ξ∈K` with margin `≤0` at *every* scale around ξ, then
no finite refinement cover by positive-margin leaves exists, at any
depth (Lemma B form: `2^c−3^{o_c}<0 ∀c`, Lean-certified instance);
**(iii)** pointwise positivity without continuity/compactness gives
neither finiteness nor uniformity — uniformity must then come from
diagonal splicing over sequences, with no explicit constant
(Sidon form: per-family `liminf d_N>0` ⟺ uniform δ by
diagonalization, δ non-explicit; explicit δ needs QINV).

**Instantiations and certification.** Hardy: (i) with explicit
margin, exact scripts, dim-3 done. Lemma B: (ii), Lean exit 0,
standard axioms, PR #73 draft. Atlas: (i) with `K=X_C`,
`m=r(τ)` radius function — equivalence written (X1), `inf r>0`
open and strictly stronger than cover-all (X6); ML-SHRINK is the
(ii)-candidate at `ξ=(−1,1)` for the shrink margin `1−α*(τ)`.
Sidon: (iii), classification written + scalar Lean; ML/OWN is
`inf margin > 0` over 𝒫, B′ is the compactness/completeness
hypothesis, QINV is the explicit Lebesgue number. GRH C5 (X4) is a
false friend of (i): dimension margin `(1−16ε)D` is not a cover
margin. Determinant budget (X3) is an attempt to *manufacture* a
margin function (`log det`) with integrality playing the role of
`inf m ≥ 0` discreteness.

**Explanation vs premise.** This is the one cross bridge that is an
explanation, not shared premise: Hardy subdivision succeeds, Lemma B
refinement fails, atlas cover-all is equivalent to pointwise
positivity, and Sidon ε is uniformity without a compact space —
all four are the same theorem read at different regularity of `m`.
It predicts exactly what each front owes: Hardy owes nothing more
in dim 3 (margin computed); Lemma B owes witness supply (ξ per
parent); atlas owes `r(τ)>0 ∀τ` or one ξ with margin ≤0 at all
scales; Sidon owes `inf margin>0` over 𝒫 plus B′, and cannot borrow
(i) because its `m` is not continuous on any compactification (X7).

**Crossed:** the abstract lemma and the pricing of every front in
inf-margin units. **To-prove:** each instantiation's margin
positivity/negativity — unchanged, uncrossed, honestly labelled.
**Kill condition:** none for the abstract lemma (proved); per
instantiation, the kill conditions of X1/X2/X6/X7. **Cheap test:**
for any new "compactness/cover/budget" proposal, demand `K`, `m`,
regularity of `m`, and which of (i)/(ii)/(iii) is claimed; proposals
that cannot answer are name collisions. **Leverage 7** — highest in
the family because it is the only bridge that *decides* other
bridges (X1, X4, X6, X7 are its corollaries/kills).

## X10 (k) Centering identity ↔ three-defect identity — PROPOSED, low

**Sources.** A1 centering `R(y)=∫₁^y E_q(t)/t²dt − c_{d,q}` exact
(scan candidate 1, classical). Sidon three-defect identity
`M[1+a(k−1)/H]−k² = 2MD+MV+B(2k+B)`, boxcar form
`c_N = 1−d_N−v_N+o(1)`, `η_N = d_N+(v_N−budget)+e_N` (written +
scalar Lean). **Bridge lemma (architecture):** *identity first,
one-sided defect bound second* — in both, the main term cancels
exactly (`c_{d,q}`; `budget+floor=1`) leaving a signed/one-sided
defect whose sign decides the theorem (Landau: `R≤y^{β−1}` excludes
zeros; Sidon: both summands `≥0`, corner iff both vanish).
**Crossed:** proof architecture and the discipline that the
centering constant must be exact, not asymptotic — a wrong `c`
destroys the sign argument on both sides (cf. χ=1 Spec false as
stated, X5). **To-prove / not crossed:** any actual bound; the
defects are unrelated quantities (prime remainder vs missing
differences), no map between `E_q` and `D,V`. Explanation: shared
premise (exact accounting), not mechanism. **Kill:** any claim
beyond architecture. **Cheap test:** none needed; statement audit
already done in X5. **Leverage 3.**

## X11 (n) Joint-vs-one-sided spurious optimum: Sidon JCO ↔ Collatz two arms — PROPOSED

**Sources.** Sidon combined certificate
(`leapfrog2/front2-combined-certificate/`): reflection-averaging
fails, covering inequality bilinear in (kernel, boundary), fixed-γ
feasible set non-convex, one-sided relaxation has spurious
`inf γ=0`; JCO joint concentration-ownership no stronger than
scalar ML until separated (referee correction binding). Collatz:
paths are joint objects `e₁~w`; gate-inclusive shrink
`(t+1)/2^k` after paying gate `c=(2t+1)/3` is spurious progress —
max gate already paid (`LOWCOST.md` §1, written); arm 1 is the hard
arm, per-a coverage decays in `a`.
**Bridge lemma (warning form, both instances proved-written):**
*optimizing one side of a joint constraint while relaxing the other
produces a spurious optimum (`γ=0`; `o(t)` post-gate shrink) that
certifies nothing about the joint problem; the exact joint
constraint (bilinear covering; max-over-gates with first-gate
decomposition) must be pinned before any optimization.* 
**Crossed:** the failure mode and its diagnostic (check whether the
relaxation's optimum is attained at a joint-feasible point; both
sides: no). **Not crossed:** any feasible point, constant, or
certificate; kernel/boundary bilinearity ≠ gate max. Mechanism:
shared *anti*-mechanism — a proved way proofs die on both fronts.
**Kill:** any transfer of optima/constants. **Cheap test:** for any
new one-sided bound on either front, exhibit the joint-feasibility
check before reporting. **Leverage 4.**

## X12 (i) E3/E4 summable budget ↔ O-8 gate budget — KILLED

**Source.** Scan candidate 4: simultaneous twist family
`∃(θ_{ℓ,ι}) ∀ℓ,ι`, summable allowances
`Σ(β_ℓ+v_ℓ(C_D))log ℓ ≤ faB³/(mk)`, common normalization absorbing
local gains. Target: O-8 threshold step
`∀c admitted, Below(Vc) → Q P c` (assumed, not pinned) and common
budget `R=Kw`. **Kill:** quantifier architecture only
(`∃ family ∀ places`, summable error, common scalar) — Collatz side
already has this shape; no lemma crosses, no O-8 obligation is
discharged or even restated more sharply. Selmer-length descent ≠
descent-first payment, crystalline defects ≠ paid-gate cost
(scan kills) apply verbatim. **Leverage 1.** Reopen only if O-8's
pinned form turns out to need a summability statement over gates —
currently it needs a threshold implication, a different quantifier
shape entirely.

---

## Counts and top leverage

**12 bridges: 2 proved (X8 template, X9 abstract lemma),
5 proposed (X3, X5, X6, X10, X11), 5 killed (X1, X2, X4, X7, X12).**
No bridge solves or discharges a target obligation today; the two
proved items are a template with proved instances and an abstract
pricing lemma. That is the honest cross-slice yield, consistent
with bridges-1000 killing this slice hardest.

Top leverage, in order:
1. **X9 (7)** — inf-margin lemma; decides X1/X4/X6/X7, prices atlas
   (`inf r(τ)`), ML-SHRINK (margin ≤0 at all scales at `(−1,1)`),
   ML/OWN (`inf margin>0` over 𝒫), Hardy (margin computed).
2. **X3 (6)** — autocorrelation-determinant encoding; only proposed
   bridge with a concrete candidate and a cheap numeric kill test;
   priced exactly: naturality + nondegeneracy + `Ω(√N)` log-det
   deficit, else ML/OWN restated. GRH source contributes accounting
   shape only.
3. **X8 (6)** — structured-subclass exclusion; proved both sides,
   self-limiting at tight identities (`λ≡0`).
4. **X6 (5)** — quantitative Lebesgue number for the atlas; converts
   cover-all existence into a priced certificate, dies cleanly if
   ML-SHRINK obstruction holds.
5. **X5 (4) / X11 (4)** — Landau centering for the χ=1 correction
   (direction-reversed for truncation/Bach, killed there);
   joint-vs-one-sided spurious-optimum diagnostic.

Standing kills to enforce in synthesis: short forms ≠ short
differences; spanning translates ≠ chart cover-all; determinant of
chain ≠ Sidon determinant without X3's encoding; one-sided prime
bound ≠ one-sided descent; 𝒫-compactness ≠ profinite compactness;
endpoint saturation ≠ Lemma B obstruction; Hardy subcover ≠ Sidon ε.
# Bridge-everything family 4 — Erdős portfolio bridges + CSV refresh audit

Doctrine: pyramid → bridge → clone; **the clone inherits the proof plan, never
the proof status.** Every bridge below lists source pyramid + certification,
target, exact lemma with quantifiers, hypotheses crossed / to-prove,
explanation vs premise, mechanism vs rows, kill condition, cheap test,
leverage. Verdicts: **proved** = the bridge lemma itself is proved at the
stated certification; **proposed** = exact statement, unproved; **killed** =
exact obstruction to the lemma as stated. A proved source theorem never
upgrades a proposed bridge. Publication gate throughout: only full
unconditional end-to-end Lean proofs are submission-ready; conditional
bridges are internal research, never represented as completed results.

State pinned at writing (Dec 10, 2026): 1168 resubmission ready, merge
`ebe3f04`, metadata corrected, package = GCH case + 15 local ZFC results,
transversal open, **not** an unconditional solve; it proves the cofinality
colouring `e` on θ = ℵ_{ω+1} (no θ-sized zero set, no positive triangle),
**not** a pair colouring `c` on κ with χ(c) = κ — the block/shift lift
`e → c` is paper-only (HIGH-CHROMATIC §1) and is the first Lean target.
1218 registered for the non-strong-limit case only
(PALOMAR-2026-12-05-000069); BNTP draft PR #14; `prefix_card_le` proved on
branch `research/prefix-card-le` (head `91ab75a`, CI green there), not in
main; `hdom`/`hzeros` gaps remain. 514 registered 000076 + 000043; part
(ii) proved stronger than the fc statement, unregistered. Explicit-formula
core: exponent-2 stack merged, truncated formula + Bach next, χ=1
correction is Sven's decision. 820: Mira's `two_pow_upper` registered,
analytic core open. 855: certification chain to audit, unrestricted
inequality open. 517: Fejér variant proved unconditionally (PR #26
merged), main unrestricted statement open. 460: no fc statement exists
upstream, so no named variant to statement-match. Alpöge: 41 RH/GRH
statements, machine-verified archive; Sernau GRH prose concordance scanned
(`~/workspace/grh-prose-scan/GRH-PROSE-SCAN.md`, roadmap/headings/targeted
dives only, B/C/D/E bodies not read); GRH import blocked by the publication
gate (a GRH-conditional input is not discharged in the same closure).

**Counts in this fragment: 16 bridges — 2 proved, 11 proposed, 3 killed**
(killed = as stated; successors named where they exist). Top leverage:
(a) 1168→1218 projection lift, (f) BNTP↔1168 transversal mechanism,
(e) 517 kernel-removal, (c) explicit-formula shared analytic core.

---

## (a) 1168 → 1218 projection lift — PROPOSED, leverage 10 [CSV E001]

- **Source + certification:** 1168 package at `ebe3f04` (GCH + 15 ZFC,
  Lean, standard axioms, resubmission-ready; transversal open). What is
  proved: cofinality colouring `e` on θ = ℵ_{ω+1}, no θ-sized zero set,
  no positive triangle; best extraction `ehr_bounds_at_outsider` under
  just 2^ℵ_ω = ℵ_{ω+1}, not full GCH. No χ statement exists in 1168 Lean.
- **Target:** 1218 strong-limit/GCH case (main statement still open;
  registered 000069 covers non-strong-limit only).
- **Exact lemma:** ∀ κ (κ strong-limit/GCH cardinal, cf κ > ω,
  2^{<κ} = κ⁺ in the pinned fc reading), ∀ e satisfying (i) e is a
  colouring of θ = ℵ_{ω+1} with no θ-sized zero set and no positive
  triangle, (ii) the block decomposition of κ into θ-many blocks with
  shift coding as in HIGH-CHROMATIC §1 — ∃ c : [κ]² → {0,1} defined by
  the block/shift rule from e such that χ(c) = κ exactly (every
  c-monochromatic-zero set has size < κ, and no colouring of κ with
  < κ colours is c-proper) and c has no forbidden monochromatic
  configuration of the 1218 statement. Quantifier order is the content:
  one uniform block/shift rule ∀κ in class, not a per-κ ad hoc c.
- **Crossed:** e and its two properties (Lean, 1168); GCH cardinal
  arithmetic at θ; paper lift (§1). **To-prove:** the lift itself in
  Lean; χ(c) = κ lower bound; that block boundaries create no new
  zero set / triangle; discharge of `hzeros` on the 1218 side (the lift
  does not touch it).
- **Explanation vs premise:** the pure shared-explanation test in the
  portfolio — if the same cofinality obstruction, transported by one
  coding rule, explains both colourings, that is mechanism, not a shared
  hypothesis paying two bills.
- **Mechanism vs rows:** mechanism (one rule, whole cardinal class);
  formalizing §1 line-by-line without the uniform statement would be rows.
- **Kill:** a κ in class + e satisfying (i) where every block/shift c
  admits a κ-sized zero set or χ(c) < κ; or proof that the lift needs
  □_κ / ◇-type extra hypothesis (literature note: e_z must be new under
  GCH alone; □_κ closest, unverified; ◇ excludes cofinality θ) — then
  the bridge is conditional-premise, not explanation, and 1168's GCH
  package does not cross.
- **Cheap test:** state the lift in Lean against the pinned fc 1218
  statement (byte-match) and attempt the zero-set bound on one block
  interface; failure localizes to boundary vs interior. Blocked
  practically on the flagged-worktree go-ahead, not on mathematics.
- **Clone ledger:** clone = 1218 GCH case inherits the block/shift plan;
  status stays open until lift + hzeros + strong-limit argument are all
  Lean-closed in one closure.

## (b) 514 dominating number ↔ 1218 `hdom` — PROPOSED (weak), leverage 6

- **Source + certification:** 514 registered 000076 (dominating number 𝔡
  and universal growth comparisons for entire functions, commit
  `51c8250`, trust high) + 000043 (parts (i)/(iii)/cardinal); (ii)
  proved, unregistered.
- **Target:** 1218 `hdom` hypothesis (prefix colour classes bounded
  < κ), currently discharged only via `prefix_card_le` on its branch.
- **Exact lemma (the only honest form):** ∀ f in the 514 growth class,
  the 𝔡-classification bound on f's dominating family implies, under an
  explicit coding of prefix colour classes as growth functions, that
  every prefix class in the 1218 colouring has size < κ — with the
  coding stated before either side is invoked. No such coding exists
  today; without it this is vocabulary ("dominating") shared between an
  entire-function invariant and a cardinal bound.
- **Crossed:** nothing mathematical; only the word. **To-prove:** the
  coding, then the implication. The real `hdom` route is (a)'s sibling
  E014: `ehr_bounds_at_outsider` under 2^ℵ_ω = ℵ_{ω+1} + `prefix_card_le`
  (branch-proved) — that bridge is proposed with both ends Lean-real.
- **Explanation vs premise:** neither yet; at best premise (a domination
  bound as input). **Mechanism vs rows:** rows/vocabulary until coded.
- **Kill:** already effectively triggered as an explanation claim — no
  coding, no transfer; keep only as a naming-collision warning.
  **Cheap test:** write the coding in one paragraph; if it needs the
  conclusion as a hypothesis, kill permanently. **Leverage 6** only
  because a real coding would unify two registered pyramids.

## (c) Explicit-formula core ↔ 820 / 855 analytic cores — PROPOSED, premise-grade, leverage 9 [CSV E007, E008]

- **Source + certification:** explicit-formula core, exponent-2 stack
  merged (Lean); truncated formula and Bach-type input not yet built;
  χ=1 correction pending Sven's decision, spec otherwise frozen.
- **Targets:** 820 unrestricted inequality (Mira `two_pow_upper`
  registered; absorption proved; analytic core open) and 855
  (certify complete dependency chain + attack unrestricted inequality).
- **Exact lemma:** ∃ θ < 1, ∃ x₀, ∀ x ≥ x₀, the truncated explicit
  formula with Bach-type zero-free input gives error O(x^θ) with
  explicit constants, in the same Lean closure — **and** (the bridge
  clause) the identical estimate, with θ and constants unchanged,
  discharges the named missing analytic premise of 820 and the
  corresponding 855 input. If 820/855 each need a different θ, height
  uniformity, or constant shape, there is no shared lemma, only a
  shared topic.
- **Crossed:** exponent-2 stack; 820 absorption step; statement shapes.
  **To-prove:** truncated formula; Bach input; χ=1 decision; the
  parameter-match clause above; connected closure (no disconnected
  toolchain theorem counts, per gate).
- **Explanation vs premise:** premise, honestly — one analytic input
  paying two bills, exactly the abc→936 shape. That is still valuable
  accounting: it says build the input once. It is not a shared
  explanation of why 820 and 855 hold.
- **Mechanism vs rows:** mechanism if the parameter-match clause holds
  (one estimate, whole height range); rows if each target gets its own
  tuned variant. E007's form (exponent 2 → 2−δ, δ fixed, uniform in
  height) is the right uniformity shape; per-height δ is
  ∀∃-weak and crosses nothing.
- **Kill:** 820's core needs uniformity the explicit formula cannot
  supply (e.g. δ → 0 in height), or 855's chain needs a different
  normalisation — then split into two premise bridges and stop
  claiming one core. **Cheap test:** pin both targets' required
  (θ, uniformity, constants) on one page against the core spec before
  building the truncated formula; mismatch is visible at spec level
  (Lamport step), costing no Lean.

## (d) Alpöge 41 statements ↔ Sernau concordance — PROPOSED as triage map only, leverage 7 [CSV E021]

- **Source + certification:** Alpöge RH/GRH archive, 41 statements,
  machine-verified (his Lean); Sernau shortened prose edition +
  `LEAN_GUIDE_CONCORDANCE.md` (roadmap/headings/targeted dives read;
  B/C/D/E bodies not read; clone flag tripped, plain-text only).
- **Target:** our explicit-formula core / Bach input; secondarily race
  triage (his V2 abc triggers the 936 bounties).
- **Exact lemma (map form, no Lean transfer):** ∀ s among the 41
  statements, the concordance assigns s a Sernau location and dependency
  path (A shortness / B abundance / C lower bound → main inequality
  m·R_tot ≤ fa(log b)⁵ → one-sided bound → zero exclusion), and the
  assignment is checkable against the archive's module structure
  (e.g. MainInequality E5 §6, OneSidedBound E6 §§3–4). That is the whole
  claim. **No Lean piece is extracted, no theorem crosses.**
- **Crossed:** dependency architecture; input-boundary honesty (prose
  conditional at stated scopes, uncertified) matching gate discipline.
  **To-prove:** nothing Lean; completeness of the map beyond headings
  would need reading B/C/D/E bodies.
- **Explanation vs premise:** neither — cartography. Its value is
  triage: knowing which of the 41 is load-bearing before racing or
  importing. E021's stronger form (GRH-conditional estimate in archive
  ⇒ Bach step reduces to removing GRH) is a conditional-premise
  reduction and is **gate-blocked**: GRH is not discharged in our
  closure, so it can never be submission-ready as stated.
- **Mechanism vs rows:** rows (41 statement locations) with mechanism
  value only in the dependency shape. **Kill:** concordance locations
  fail spot-check against archive modules ⇒ map is unreliable, drop to
  roadmap-only. **Cheap test:** spot-check 3 statements end-to-end
  (location + dependencies) in plain text. Adjacent real adjacency from
  the scan: A1 signed Landau criterion + exact centering is genuine
  Mellin/residue machinery for our core (classical, no Alpöge
  dependency) — that is a separate proposed bridge, leverage 7, and it
  gives criterion architecture, not truncation bounds or Bach constants.

## (e) 517 Fejér kernel-removal ↔ 517 main — PROPOSED, leverage 9 [CSV E006]

- **Source + certification:** Fejér variant proved unconditionally,
  PR #26 merged, submit snapshot ready; main unrestricted statement
  open; Jordan's conjectures.io claim is a do-not-touch boundary, not
  an input.
- **Target:** 517 main statement, exact fc form.
- **Exact lemma:** ∀ admissible kernels K replacing Fejér K_n with
  K ≥ 0, ∫K = 1, concentration o(1) uniformly in n, the Fejér-variant
  bound implies the main 517 bound with the **same constant**, uniformly
  in n — and the main statement's implicit kernel class is contained in
  the admissible class. Both clauses needed; the second is where
  kernel-removal usually dies.
- **Crossed:** Fejér positivity; packaged variant proof. **To-prove:**
  admissible-class containment; constant preservation (no 1+o(1) loss
  that changes the stated constant); uniformity in n.
- **Explanation vs premise:** explanation if positivity + concentration
  is *why* Fejér works and the main statement needs nothing more;
  premise if the main statement secretly uses Fejér-specific structure.
- **Mechanism vs rows:** mechanism (one kernel class, all n).
  **Kill:** a kernel in the main class violating positivity/concentration
  where the bound fails, or constant loss unavoidable ⇒ Fejér variant
  is a named variant only, main needs new idea. **Cheap test:** spec
  diff — write main statement's kernel hypotheses beside Fejér's;
  containment either reads off or it doesn't (Lamport before Lean).

## (f) BNTP transversal obstruction ↔ 1168 transversal (open) — PROPOSED, same-mechanism question, leverage 9 [CSV E015, E028]

- **Source + certification:** BNTP draft PR #14 (head `ea78156`,
  +1,009/−0): pair Erdős–Rado proved from scratch,
  `exists_free_transversal` ported from 1168, bounded-neighbourhood
  obstruction proved; local lake build exit 0, standard axioms, zero
  sorry; CI Lean/statement/metadata PASS, API-docs FAIL is the merge
  blocker. Honest ceiling: rules out Theorem A′ at GCH parameters only;
  does not decide 1218.
- **Target:** 1168 transversal statement (open; do not submit
  transversal yaml; package at `ebe3f04` excludes it).
- **Exact lemma (two directions, keep separate):**
  (f1, proved — see below) the port itself.
  (f2, proposed) ∀ bounded-neighbourhood hypergraphs H in the 1168
  transversal class under GCH, the BNTP obstruction bound (neighbourhood
  bound as explicit function of κ) is exactly the threshold: below it
  `exists_free_transversal` gives a free transversal, at/above it the
  BNTP construction blocks one — i.e. one mechanism with a sharp
  parameter, explaining both the 1218 A′ kill and the 1168 open case.
- **Crossed:** ported transversal lemma; obstruction at GCH parameters.
  **To-prove:** explicit bound f(κ) (E028's clause); that 1168's class
  and BNTP's class are the same class at matching parameters; reverse
  direction (obstruction ⇒ 1168 transversal fails/succeeds as stated).
- **Explanation vs premise:** explanation iff the threshold is sharp
  and shared; premise if BNTP is merely a tool imported into 1218.
  Currently: tool imported (proved), shared-threshold explanation
  proposed. **Mechanism vs rows:** mechanism — bounded neighbourhood is
  a generating property, not a row count; contrast Samotij-container
  bridge (killed as stated: no exact fingerprint lemma for live
  parents, E024 remains proposed with that exact gap named).
- **Kill:** parameter mismatch — 1168 transversal needs neighbourhood
  bound o(κ) while BNTP obstruction only bites at Θ(κ) (or vice versa),
  leaving a gap neither side covers; then they are cousins, not one
  mechanism. **Cheap test:** write both bounds as explicit functions of
  κ on one page; overlap/gap is arithmetic, no Lean needed.

---

## Further real bridges (same doctrine, compressed)

**G1. Transversal port 1168 → 1218 — PROVED (Lean, in BNTP PR #14).**
`exists_free_transversal` ported and used; pair Erdős–Rado from scratch.
Crossed: the lemma. To-prove: nothing for the port; merge blocked on
API-docs CI, and the port's status does **not** transfer to 1168
transversal (open) or to 1218 main (open). Mechanism, explanation-grade
as a tool; leverage 8. Kill: none — proved; scope kill only (A′ at GCH
parameters, not 1218).

**G2. `prefix_card_le` → `hdom` discharge — PROVED on branch, not in main
[CSV E014 with `ehr_bounds_at_outsider`].** ∀ strong-limit κ in class,
prefix colour classes < κ under 2^ℵ_ω = ℵ_{ω+1} alone. Crossed: branch
proof `91ab75a`, CI green there. To-prove: merge to main; `hzeros`;
strong-limit argument. Premise-grade (one bound feeding 1218), mechanism
shape (uniform in κ). Cheap test: merge + replay at exact commit.
Leverage 9 — it removes one of three named 1218 gaps.

**G3. 514 (ii) statement-match — PROPOSED, leverage 8 [CSV E005].**
Registered 𝔡-classification (000076) + proved stronger (ii) ⇒ fc
`length_variant` exactly, ∀ f in stated order/type class, no extra
growth hypothesis. Crossed: stronger proof; dominating comparisons.
To-prove: registry entry for (ii) (Sven's click), byte-exact fc
comparison, v2 reconciliation of stronger vs fc-exact statement.
Premise/accounting, not explanation; rows-grade but gate-critical —
514 is coverage-ladder rung 1, and (ii) unregistered is the rung's
missing tread. Kill: stronger statement does not imply fc-exact form
without extra hypothesis ⇒ restate, don't submit.

**G4. 936 quartet / abc — KILLED as explanation, premise only
[CSV E004, E036].** ∀ variants in quartet, abc with weak exponent ⇒
variant: shared premise accounting, one input paying four bills. Dressed
as shared explanation it is killed (E036); kept honestly as conditional
premise reduction. Mechanism: no. Leverage 7 as accounting (Alpöge V2
abc makes the premise live), 0 as explanation. Clone inherits nothing
until abc is discharged in-closure, which the gate requires and nobody
has.

**G5. 460 spec bridge — PROPOSED, leverage 8 [CSV E009].** ∃ named
variant V460, source-faithful, implying proper-only divergence, not
vacuous, such that proving V460 unconditionally is a submission target.
Crossed: proper-only divergence; η_D ≥ 1/2 by parity; split
concentration refuted. To-prove: Sven's authorization of a named variant
or full pointwise divergence; M_D sign. Neither premise nor explanation
— spec pinning (Lamport step). Kill: no source-faithful variant exists
⇒ 460 stays internal until full divergence. Cheap test: draft V460
statement + source audit, no Lean.

**G6. 881 order-12 repair — PROPOSED, leverage 7 [CSV E011].**
`old_card_tight` + explicit side-condition H ⇒ k=12 construction bound;
without H, finite counterexample. Crossed: k=12 not proved (supersedes
earlier induction-core note). To-prove: H is the *right* repair
(source-faithful), then construction. Mechanism if H is one uniform
side-condition; rows if per-k patches. Kill: H smuggles the conclusion.

**G7. Asymmetric-kernel framework change (30) — PROPOSED, strengthened
written, leverage 10 [CSV S014/E016; see CSV refresh].** ∃ (K_L, K_R),
K_L ≠ reflected K_R, ∃ ε > 0, covering inequalities certify
γ < 2√2/3 − ε ∀ large N, Sidon A. Crossed (written, Leapfrog² Phase 1):
reflection-averaging **fails** — covering inequality is bilinear in
(kernel, boundary), fixed-γ feasible set non-convex, explicit averaging
counterexample (p = (0,1), average covering 3/4 < 1); one-sided
relaxation spurious (inf γ = 0), so asymmetry needs kernel + boundary
jointly. **Not crossed:** model B ⇒ Sidon bound implication (pinned by
analysis, Sidon implication unproved — referee correction binding);
no γ < floor certificate exists; (G, τ, e(t)) pricing still owed by the
asymmetric burner. Explanation-grade if certified (framework ceiling
itself is the mechanism); kill = dual obstruction extending to whole
asymmetric class, which redirects everything to ML/OWN. Cheap test:
small asymmetric LP, exact rational certificate, sign of γ_asym − floor.

**G8. ML/OWN quantitative ownership deficit (30) — PROPOSED, the missing
lemma, leverage 10 [successor to S002].** ∃ δ > 0, ∀ large N, ∀
near-extremal Sidon A, joint-ownership/short-pair deficit at √N scale
≥ δ in coefficient units (directional form: small deficit ⇒
concentration where e(t) large, priced against asymmetric cross-term).
Crossed: Pareto frontier is quadrant corner (0, budget = 1 − 2√2/3),
η = d + (v − budget) + e, both currencies vanish jointly or coefficient
below floor (written + ParetoScalar.lean exit 0); renewal tightness
I = 1/√2 − 2/3 exact, V equality has no margin, slack collapses to
D-term. To-prove: δ itself; class-P nonemptiness; classification is
exclusion-style. Explanation; mechanism (∃δ∀family). Kill: falsifier
family with deficit → 0 (must be genuinely non-cyclic: cyclic lifts have
liminf N^{1/4}D ≥ 1/2). Note quadrant correction: both summands ≥ 0,
level planes trade within quadrant — "no tradeoff" phrasing was wrong,
corner/stability stands.

**G9. Bulk/cluster-budget extension → δ — KILLED [CSV E003/S007].**
Σα_i² ≤ 1 saturation (endpoints spend 1/2 + 1/2) cannot yield δ:
monotonicity wrong way, ledger short every c, consistent with D = 0
(D-term verdict). Endpoint shape alone also killed earlier (both
profiles jointly realizable, low-digit placement). Successor is G8, not
a finer budget. Mechanism claim dead; budget inequality itself remains
true and useful accounting.

**G10. Soft ownership survival / qualitative finite tests — KILLED as
stated [CSV S002, S003/X001 narrowed].** Weak limits lose owner identity
(S002 soft form refuted); qualitative finite tests cover nothing —
unique owning pair is the Sidon definition in difference form, wedge /
three-edge checks are corollaries every Sidon set passes. Survivors only
in quantitative form: X011 Taylor persistence (f ≥ η/2 on radius
√(η/M)) + ML/OWN (G8). Finite-obstruction module is not the solid half;
that framing is superseded.

---

## CSV refresh audit (bridges-1000)

File: `csv-refresh.csv` beside this fragment (id, old_status, new_status,
reason). Method: ids grep-verified against `BRIDGES-1000.csv`; old_status
copied from the CSV; no invented ids. Groups:

- **Bulk extension killed** (SYNTHESIS caveat, D-term verdict): E003
  survivor→killed, S007 candidate→killed. S018/S035/S046 flagged
  candidate→candidate-narrowed as same-mechanism inferences (bulk
  saturation / finite profile net / unique-owner charging) — **not**
  named in the SYNTHESIS caveat; owner to confirm before applying.
- **Soft ownership refuted → ML/OWN**: S002 survivor→killed (as stated;
  ML/OWN is a new lemma, G8, not this row revived).
- **Qualitative finite tests dead**: S003 survivor→candidate-narrowed,
  X001 survivor→candidate-narrowed (conditional subcover logic stands;
  qualitative-witness premise dead, quantitative X011 + ML/OWN required).
- **Asymmetric symmetrization counterexample + model B pinned (written)**:
  S014 candidate→survivor, E016 survivor→survivor (annotation),
  S029 candidate→candidate (annotation, dual-certificate form). γ < floor
  still unproved; model B ⇒ Sidon unproved.
- **Adapter / O-8 tonight verdicts**: C004 candidate→candidate-narrowed
  (single universal template impossible at any budget; O-8 pinned as
  equivalence O8 ⟺ StepOn Residual11 given named inputs — reformulation,
  not route around; atlas exact union 50.99% → 75.42%, 568 classes;
  survivors refute atlases (i), not strategy (ii); cover-all ⇔ template
  near every profinite τ; ML-SHRINK at τ = (−1,1) is the residual).
  C098/C099 candidate→candidate-narrowed (adapter-dependent rule
  transfer, same verdict by grep). DeepSeam clocks now Lean-certified
  (PR #74) — crossed hypotheses upgraded, status unchanged.
- **Lemma B certified tonight**: C021 survivor→proved (Lean exit 0,
  standard axioms, zero sorry; draft PR collatz #73, head `98065ef`,
  no merge). Exact label retained: Def-6.3 pre-report refinement only;
  one mechanism credit, not 1,338.
- **Step-matrix annotation**: `STEP-MATRIX.md` has landed (106 coded
  moves, 88 transitions, 18 right-censored; selection/success bias
  stated; smoothed absorption CERT 0.5398 / KILL 0.3216 / REG 0.1386 is
  prior-dependent, not evidence). **All 1000 CSV rows still carry
  `step_transition=pending-step-matrix`** (verified: single distinct
  value). This is an annotation debt, not a status change, so no
  per-row status refresh is issued for it; the owed pass maps each row
  to a step type (BRG for E001-class lifts, ADP for C004-class, FIN for
  Sidon finite-obstruction rows, FRM for ports/certificates) and scores
  P_smoothed × shrunken credit with feasibility supplied by the
  obligation. Cross-program bridges are predictions, not observations
  (no cross-program empirical transitions exist). Frozen-sampler test
  is protocol-ready, not run.

No other rows' statuses predate a verdict I can cite; E002/S001 (uniform
D-gap) remain survivor — no δ proved, no falsifier, ML/OWN is the named
gap, which is what survivor means here. Template rows E037–E300 repeat
60 mechanism nodes × templates; none is individually refreshed absent a
row-specific verdict.

## Boundaries

Nothing above submits, merges, or posts anything. 1168 resubmission,
514(ii) registry entry, BNTP/Lemma B/DeepSeam merges, and any fc upstream
PR remain Sven's per-action clicks. Proposed bridges are exact
statements awaiting proof, not results; killed bridges are results
about routes, kept with reasons.

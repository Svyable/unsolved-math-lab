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

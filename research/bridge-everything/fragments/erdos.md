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

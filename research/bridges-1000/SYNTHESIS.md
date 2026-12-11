# Search 1000 bridges — synthesis

Sven's command: "Search 1000 bridges." Filter: mechanism that generates
survivors vs crossing rows. Spray breadth, chisel survivors. This is
search, not siege: no bridge below is claimed proved. Labels:
computational / written / Lean-checked (seed) kept distinct throughout.

## Headline counts (1000 candidates, 1000 unique lemmas)

- mechanism_vs_rows: mechanism 734 / rows 175 / vacuous 91
- status: survivor 103 / candidate 611 / killed 201 / vacuous 85
- premise_vs_explanation: explanation 664 / premise 202 / neither 134
- uniformity: exists-gap-forall 356 / forall-survivor-rule 304 /
  finite-instance 200 / other 82 / forall-exists-weak 37 /
  exists-bound-false 21
- By slice: Collatz 300 (mech 181/rows 70/vac 49; killed 103),
  Sidon 200 (182/11/7; killed 21), Erdős 300 (245/42/13; killed 27),
  Hardy+cross 200 (126/52/22; killed 50). Cross-problem slice killed
  hardest, as it should: analogy without exact transferred object died.

Table: `BRIDGES-1000.csv` (schema: id, source, target, exact lemma,
mechanism verdict + justification, premise/explanation, uniformity
shape, leverage, cheap test + result, status, hypotheses cross /
remaining, step_transition). Fragments + notes in `fragments/`.
Step-matrix (separate burner) had not landed at assembly; every row
carries `step_transition=pending-step-matrix`. No competing matrix built.
When it lands, score/sample candidates against step transitions per
Sven's doctrine (predict next, censored data explicit, mechanism ≫ rows
credit) — annotation pass owed, not done here.

## Top 25 (leverage × mechanism × survivor × explanation)

Leverage 10 survivors:
- C001 MB1: L3+L5 contingency → StepOn for all 222 survivors incl.
  180 with H_S=∞. Mechanism, ∀-survivor rule. (Back-prop burner owns
  hblock/hrep execution; bridge points at it.)
- C002 atlas certificate-assembly rule: valid paid path + assembled
  arithmetic certificate for every one of 426 classes mod 12288.
  Mechanism only if assembly is a rule, not 426 batches.
- C003 connectivity iff → Q(b) ∀b: finite path via shortcut steps +
  paid comparisons, separating component converse. Already Sven's
  zero-axiom certificate; bridge is path-existence per mechanism class.
- E001 1168→1218 projection-lift: cofinality colouring e on ℵ_{ω+1}
  lifts via block/shift to pair colouring c, χ(c)=κ. The pure
  shared-explanation test; lift paper-only, first Lean target.
- E002/S001 uniform D-gap + inverse completeness ⟹ ∃ε uniform theorem.
- E003 middle-fill obstruction from endpoint budget saturation.
  CAVEAT (D-term verdict, landed during assembly): bulk/cluster-budget
  extension cannot yield δ — monotonicity wrong way, ledger short every
  c, consistent with D=0. E003/S007 route killed exactly; rows retained
  with verdict noted here, status in CSV predates verdict.
- S002 ownership-survival under rescaling. CAVEAT: soft-topology form
  refuted by D-term verdict (weak limits lose owner identity). Surviving
  form is ML/OWN: quantitative joint-ownership/short-pair deficit at
  √N scale — that is the real missing lemma.
- X001 Hardy local-certificate finite-subcover → Sidon uniform ε.
  CAVEAT: D-term verdict — qualitative finite tests cover nothing,
  finite-test exhaustiveness false. X001 survives only with quantitative
  witnesses (X011 Taylor persistence) + ML/OWN, not qualitative tests.

Leverage 10 candidates: S004 endpoint-gap injection into missing short
differences (charging; Fang caveat: endpoint-location ownership does
not distinguish Fang non-Sidon examples — injection must be quantitative,
not location-based), S014/E016 asymmetric-kernel framework change
(same bridge found independently in two slices — dedupe note), S016
joint-vanishing exclusion D,V,B, C016 Residual11 audit compile
(premise/infra, leverage 10 but not explanation).

Leverage 9 survivors: C005 BC-F paid-label rank descent ∀ survivor;
E006 Fejér kernel-removal → 517 main; E007 820 exponent-gap core;
E014 ehr_bounds_at_outsider under single cardinal equation → 1218 hdom;
S003 candidate exhaustiveness (caveat as X001); X002 Hardy short-memory
separating pair → Collatz state-compression impossibility (cheap test:
n=85 vs 213 mod 128, v₂(3n+1)=8 vs 7 — residue state insufficient);
X004 Fang averaged-vs-exact separating witness → Hardy Farkas;
X007 test-family monotonicity floor (why finer grids dead both sides);
X011 Taylor persistence radius; X019 PSD-cone duality Sidon↔Hardy.

Full exact lemmas, cheap tests, crossing ledgers: CSV rows by ID.

## Cheap tests (mathjackhammer results)

Run on top tiers, exact arithmetic, honest labels: Collatz arm/meeting
identities PASS; async meeting 1998/1998 vs synchronous 1126/1998
(clue: paid comparisons/asynchrony is the mechanism); seam clocks PASS,
adapter inconclusive (later verdict: 351 charts 50.99%, single template
impossible); C4 fingerprint density 1/153 exact, survivor-count
transfer FAIL (MB6 stays proposed); first-below clocks grow 81→183
(uniform-clock shape FAIL, as required). Sidon: Singer exact construction
p=5..31, missing short diffs near-zero (Singer alone cannot kill
cover-zero); unique-owner violations 0/2044 exhaustive; Fang proxy:
averaged coverage without Sidon exists (ownership discriminator
supported as collision statistic only, per D-term verdict). Erdős:
2√2/3 floor arithmetic (Track-B γ exceeds floor 2.83e-5 — symmetric
tuning cannot cross). Cross: 14 exact computations incl. finite-subcover
margin 101/11520>0, separating pairs, Hankel PSD. Bounded misses
recorded as clues everywhere; kills only on exact obstruction.

## Kills that are results (201 killed + 85 vacuous)

Velazquez cover as stated (M18: dead in form, one mechanism credit,
"Def-6.3 pre-report refinement only; computational replay, Lean
pending"; reusable Lemma B theorem = C021); uniform clock bound;
Samotij container survivor-count; narrow SWING both-arm; Lee; Karadzhov;
Markov concentration; finer symmetric Sidon grid (floor exact);
endpoint-shape alone (jointly realizable); per-family ε quantifier swap;
V alone (tight); D→0 alone (joint vanishing required); CHO×Hou–Zhao
hybrid (variance wrong way); abc-as-explanation (premise, E036);
variant-renaming vacuous; ownership uniqueness → reverse Collatz tree
(multi-predecessors); BNTP transversal (unbounded reverse neighbourhood);
density-budget transfer (scale mismatch). Row-level batches killed as
bridges with batch value retained in justification column.

## Recommendation: next bridge to attack

**S014/E016 asymmetric-kernel framework change** — ∃ asymmetric kernel
pair (K_L,K_R), K_L ≠ reflected K_R, certifying γ < 2√2/3 − ε for fixed
ε>0 where symmetric kernels provably cannot cross. Passes Sven's test:
handles the mechanism (framework ceiling itself), not rows; uniformity
shape ∃ε∀family exactly; shared explanation (one kernel construction,
both endpoint configurations); not killed by D-term verdict (which killed
budget extension, qualitative tests, soft ownership — not framework
change); not owned by running burners (D-gap/Fang, finite-obstruction
landing, adapter, back-prop, M18 all elsewhere); cheap first test
exists (small asymmetric LP/kernel search vs symmetric floor, exact
rational certificates as in Track B). Scoped attack: (1) asymmetric
kernel LP at small m, exact arithmetic, measure γ_asym − 2√2/3 sign;
(2) if negative margin, covering-inequality certificate + Lemma-2.1-style
framework statement; (3) if floor persists asymmetric, that is an exact
obstruction result — framework ceiling is wider than symmetric class,
which redirects all effort to ML/OWN. Either outcome flips the program.

Second: E001 projection-lift (pure explanation test; blocked on flagged
worktree go-ahead). Third: ML/OWN quantitative ownership deficit
(D-term coordinator's missing lemma; S002/S004 quantitative forms).

## Boundaries

Nothing proved here. Survivor = passes mechanism+uniformity filter on
statement. Clone ledgers on every row; status never transfers.
D-term/adapter verdicts landed during assembly and are folded in as
caveats above; CSV statuses predate them for S002/S003/S007/E003/X001.

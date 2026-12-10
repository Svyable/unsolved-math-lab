# Forced-window functional: definition-first verdicts (Front 2)

Status: **DRAFT — written analysis + exact replay only.** No improved Erdős #30
coefficient is claimed, no Lean certification of any implication is claimed,
no Palomar submission. Follows the PR #33 / #38 / #44 pattern. Base: `main` @
`16295eb`. Branch `research/forced-window-functional`. This note is the
definition-first burner (Front 2, Sven's call Dec 10, 06:33 CT; constraint
update Dec 10, 06:41 CT): spec the object by what it must DO, test candidates
against the spec, kill what unlocks nothing. A killed definition is a result,
not a failure.

## 0. Verdicts first

| Candidate | Verdict | Exact obstruction |
|---|---|---|
| (a) Window-defect functional (sup window deviation) | **KILLED** | Mean-spacing transfer (8b6283e): a randomly jittered lattice matches the entire window-variance curve exactly, so no functional of pair-density + window-variance alone can force a bad window. |
| (b) Transport cost F(B) = Σ\|J(t)\| | **KILLED** (as a contradiction route; the definition survives as infrastructure) | DTC bulk-capacity bottle (7b9688f): seam cap (1/2+o(1))q vs (1/4−o(1))q injected — factor 2 the wrong way; generic bulk has Θ(q²) doubled classes. Second kill: mean-spacing — its required side is pair-law data the jittered lattice also satisfies. Plus a third gap: the repair upper bound assumes Singer proximity, unproved for saturating families. |
| (c) Middle-rigidity invariant (seam gap) | **KILLED** | Already positive on Singer sets (no ends, no saturation): `seamGap 1 1 0 = 1` (Lean-checked). Deletion-star: one deletion clears arbitrarily many conflicts, so no local counting invariant can bound the defect. |
| (d) Triple-pattern measure | **PINNED, NOT KILLED — forcing OPEN** | Provably registers what pair statistics cannot see (finite witness: two sets, identical η, different triple patterns). Pure triple *counting* is KILLED BY SCALE (patterns ≫ forced triples by ~m^(3/2)); the live forcing must be distributional (joint law / forbidden region), not a count. The forcing lemma is the coordinator's triple test, stated as a SPEC in the Lean file. |

Net: no definition on pair statistics unlocks anything — that whole class is
dead by the mean-spacing transfer, not by lack of trying. The only live object
is the triple-pattern measure (d), and its forcing is an open lemma, not a
result. Nothing here beats the 8.5×10⁻¹³ HZ penalty or closes the 2.83×10⁻⁵
gap to 2√2/3.

## 1. Fingerprints (what the definition must do)

Adapted from the DEFINITION-ZERO discipline (T1 fingerprints are necessary,
not sufficient; a candidate failing one cannot prove the statements that
force it). The blocked implication is: two crowded ends + short-distance
coverage ⟹ a forced bad window (equivalently, saturation is impossible).

- **F1 — Forced nonvanishing.** The ends + short-distance coverage force the
  functional nonzero somewhere (the forced bad window, as a property of the
  object). Failing F1 is the common death: every known forced quantity is
  compatible with a uniform middle.
- **F2 — Checkable on finite data.** Computable on the replay scale (the
  2,721,180 UBI brackets, the Singer sets, the endpoint-concentrated sets,
  the exhaustive v ≤ 19 corpus used here).
- **F3 — Not circular (T-CIRC).** No admissibility clause restates the target
  implication. A definition whose "forced" property *is* "there is a bad
  window" fails, however the functional is dressed.
- **F4 — Beats the bar or kills with a reason.** Either a strictly stronger
  penalty than 8.5×10⁻¹³ with uniformity, or an exact obstruction /
  counterexample showing why no such object can exist on those statistics.
- **F5 — Strictly finer statistics than the pair law (Sven, Dec 10, 06:41).**
  The object must register a configuration that pair-density and
  window-variance cannot see. Any functional built from those two statistics
  alone is KILLED by the mean-spacing transfer (see §2).

## 2. The mean-spacing kill (8b6283e) — why the whole pair class dies

Under minimum-width endpoint packing, the middle pair-density curve is
FORCED: bulk differences at scale m follow min(s,1)·ds, i.e. #{bulk diffs
≤ tm}/m → t²/2 (t ≤ 1), t − 1/2 (t ≥ 1); and the window-variance curve is
forced with it: V_h/m² → v(t) = t − t² + t³/3 (t ≤ 1), 1/3 (t ≥ 1).
A randomly jittered lattice — one independent uniform point per unit cell,
common phase uniform on [0,1) — matches that pair law AND the entire
variance curve exactly (Torquato–Stillinger, §V A). The lattice is not an
integer Sidon set (it has distance multiplicities) and is not a
contradiction. Hence:

- Any functional of pair-density + window-variance alone takes its
  "uniform" value on a non-contradictory object. It cannot force a bad
  window. This kills (a) outright, including every tuned variant of it
  (sup, L², multi-scale, seam-anchored — all are pair statistics; the UBI
  functional E = ∫4r|S_r − w_r|² is the L² member of the same dead class,
  already fully exploited by the cluster-budget equality case).
- It kills the *required* side of (b) a second time: the local-bound plateau
  (LB-1, F ≥ (1/2−o(1))mH) is pair-law data. The jittered lattice satisfies
  the same pair law, so the plateau cannot separate a saturating family from
  a non-contradictory control.
- What it does NOT kill: anything that sees triple (or higher joint)
  statistics. The lattice's triple law differs from a Sidon set's (see §4).

The mean-spacing note is explicit that this falsifies only a proposed
obstruction based on nonrealizability of the limiting pair density or
variance. It does not prove saturation possible.

## 3. Per-candidate verdicts

### (a) Window-defect functional — KILLED (mean-spacing)

Definition pinned in `ForcedWindowFunctional.lean`: `windowDefect B v` is the
sup over cyclic windows of the v-scaled deviation |count·v − |B|·w|.
Required property (SPEC `window_forced_SPEC`): ends + coverage ⟹
`windowDefect B v ≥ threshold` for a fixed positive threshold. FALSE as
stated, by §2: the jittered lattice is the counterexample at the level of
the limiting curves. Finite-scale support: on the exhaustive corpus
(v ≤ 19, 10,163 sets with ≥ 2 marks), the window functional is
noise-dominated — Singer sets have W ≈ 0.74–0.96 against a median of 0.87,
so it cannot even separate perfect sets from typical sets at this scale;
and full short coverage coexists with small W (min W = 0.4619 over
coverage-1 sets). The functional's forcing content was already exhausted
by the boxcar ℓ² inequality whose saturation case is the cluster budget
(Σα² ≤ 1 + equality forces hole-filling). Nothing remains in it.
T-CIRC status: the definition itself is not circular (sup deviation is a
legitimate object); the *forcing claim* is the open implication restated,
and the mean-spacing transfer shows it is false.

### (b) Transport cost F(B) = Σ|J(t)| — KILLED (three independent reasons)

Definition pinned (`fillingCost B v`), already existing in TRANSPORT-FLUX.md
§1 as W₁(η⁺, η⁻). Required property: required filling cost (from endpoint
geometry) > permitted filling cost (from subcritical Singer edits), with
both sides in the same units and regime. The comparison itself is one line
of arithmetic (PROVED `transport_comparison`); the two bounds are the
content, stated as SPECs. All three fail:

1. **Bulk capacity (DTC, 7b9688f).** Isolation closes — saturation forces
   ≥ (1/4−o(1))q isolated short case-A classes injecting to the bulk — but
   every structural route caps the bulk at ω(q) or worse against (1/4−o(1))q
   injected. Tightest is the seam-pair cap A_s ≤ kL·kR = (1/2+o(1))q, which
   fails by exactly a factor 2. The missing Bulk-Capacity Lemma cannot
   follow from current hypotheses: a generic bulk has Θ(q²) doubled classes.
   Finite-scale support: on the exhaustive corpus, min P/injected = 2.000
   (B = [0,2,3,8], v = 9, injected = 1, h = 2) — capacity is at least 2× the
   injection everywhere, never binding.
2. **Mean-spacing (§2).** The required side (LB-1 plateau) is pair-law data
   the jittered lattice also satisfies.
3. **Proximity gap (new here).** The permitted side (UB-1/UB-2, Singer-edit
   charging) applies to *repairs of a Singer set*. A saturating family need
   not be a Singer repair at all — Singer proximity for saturating families
   is itself unproved (c28ddd0 separates short coverage from Singer
   proximity). Even if the Uniform Insertion-Cost Lemma and the incidence
   bound L both landed, the comparison would still need a proximity lemma
   to bite. So (b) has two open lemmas on the upper side, not one.
   Finite-scale support: flux cost does not detect bad windows — the maximum
   F on the corpus (44) is attained by a below-median-W set (fraction 1.000
   of the overall max among W ≤ median sets).

F(B) survives as infrastructure (it unifies variance, prefix kernels,
collisions/holes, cumulative deficit, homological filling), but it does not
unlock the contradiction, and no weighting of it can: a weighted flux cost
with increasing weights prices the payback distance, whose lower bound is
open, and still has no upper bound to contradict it against. Weighted
variants reduce to the open conversion lemma C2L.

### (c) Middle-rigidity invariant — KILLED (Singer positivity + deletion star)

Definition pinned (`seamGap kL kR injected = kL·kR − injected`). Required
property: the invariant vanishes on every uniform bulk and is forced nonzero
by the ends (assembly PROVED `rigidity_assembly`; the vanishing premise is
SPEC `seamGap_uniform_SPEC`). The premise is FALSE: `seamGap 1 1 0 = 1`
(Lean-checked `example`) — the gap is already positive with zero injection,
on data with no ends and no saturation. So the invariant cannot separate.
Deeper reason: the deletion-star phenomenon (DELETION-STAR.md) — one deletion
can clear arbitrarily many conflicts (a star through one point, no pair
shared) — shows no local counting invariant can bound the defect; bounded
pair overlap plus cross-difference obstructions, even together, cannot yield
an endpoint-independent bound on one deletion's payoff. Any (c)-candidate
built from local counts inherits this. The only forced quantities available
(flux plateau, hole-filling counts, injected partners) are all PRESENT in a
generic uniform bulk, hence cannot imply a bad window. A (c)-invariant would
have to vanish on every uniform bulk while being forced nonzero — no such
quantity has been exhibited, and the star shows local ones cannot work.

### (d) Triple-pattern measure — PINNED, NOT KILLED; forcing OPEN

This is the new definition this front produces (Sven's 06:41 constraint:
the object must see triples and integer difference constraints).

**Definitions** (pinned in `ForcedWindowFunctional.lean`):
- `triplePatterns B H` — the set of realized gap-patterns (y−x, z−y) for
  x < y < z in B with z−x ≤ H (deduplicated list).
- `tripleCount B H` — the raw triple count (with multiplicity).
- `endpointTriplePatterns E B H` — the joint patterns (x−e, y−x) for e in
  the endpoint cluster E and x < y middle marks with y−e ≤ H. Marginals are
  pair-law data; the joint law is not.
- `endpointTripleCount E B H`, `tripleCapacity H = H(H+1)/2` (pattern capacity).

**Why it is on the right statistics (PROVED, finite witness).** B = [0,1,3]
and B′ = [0,2,3] on v = 7 have the same difference set {1,2,3}, hence
identical η = [0,0,0], but different realized gap-patterns {(1,2)} vs
{(2,1)} (Lean-checked `example`, replay check K-d). Pair-density and
window-variance are functions of η alone, so they cannot see this
difference; the triple-pattern measure can. The object therefore passes F5
by construction, and passes T-CIRC (it does not restate the target: it is a
pattern list computed from the set).

**Why pure triple counting is dead (KILLED BY SCALE).** A counting forcing
would need endpoint-mixed triples to outnumber gap-patterns, forcing two
triples to share a pattern — impossible under Sidon uniqueness, since a
pattern (d1,d2) pins its pair (e,x) via d1 and occurs at most once (SPEC
`triple_counting_SPEC` states the exact inequality). But at local scales
the count is vacuous: with k_L ~ √m/√2 endpoint marks, forced
endpoint-mixed triples number ~H²/m^(3/2) against capacity ~H²/2 — short by
~m^(3/2). The same estimate kills plain triple-pattern counting (patterns
~H²/2 ≫ triples ~m·(H/m)³ at H = O(m)) and two-endpoint triples. Recorded
so the triple test is not wasted on a count.

**What is live.** The distributional SPEC (`triple_forcing_SPEC`): under
ends + short coverage, the endpoint-triple joint pattern measure has a
forced feature — some realized endpoint-mixed pattern satisfies a predicate
`Forced` the pair law does not predict. `Forced` is left abstract on
purpose: pinning its exact form (a forbidden region, an atom, a joint-law
deviation from the product of marginals) IS the triple test, owned by the
Sidon coordinator. The conclusion is an existential over the pinned pattern
list, not a count. Verdict: NOT KILLED, NOT UNLOCKED — the definition the
triple test needs, with its forcing lemma open.

**What would kill (d) next.** If the coordinator's triple test shows the
joint pattern measure of a saturating family is also matched by a
non-Sidon control (a triple-level jittered lattice), (d) dies the same
death as (a). If the test finds a forced joint-law feature, (d) is the
object that carries it into the coefficient.

## 4. Replay

Run `python3 research/sidon-three-defect/forced-window-functional-replay.py`
(stdlib only). Exhaustive linear Sidon sets, odd v ≤ 19 (10,163 with ≥ 2
marks; 10,262 counting the 99 singletons, as in DEFECT-TRANSPORT.md), plus
Singer sets q = 2, 3, 4 (v = 7, 13, 21). Exit 0, all checks passed:

    sets=10163 singer={7: (F=0, W=0.7423, cov=1.0), 13: (F=0, W=0.8846, cov=1.0),
                       21: (F=0, W=0.9583, cov=1.0)}
    K-a minW among coverage==1: W=0.4619 B=[0,1,3] v=5
    K-b min P/injected (h=2): ratio=2.000 B=[0,2,3,8] v=9 injected=1
    K-c medianW=0.8709 maxF=44 maxF among W<=median=44 fraction=1.000
    K-d eta [0,1,3]=[0,0,0] eta [0,2,3]=[0,0,0] patterns [(1,2)] vs [(2,1)]
    ALL CHECKS PASSED

K-a: full short coverage (H = ⌊√v⌋) coexists with small window defect.
K-b: bulk capacity ≥ 2× injected everywhere (never binding). K-c: flux cost
does not detect bad windows (max F attained below the median W). K-d: triple
patterns separate equal-η sets. Sanity throughout: P = T + 2Q on every set.
Note the window functional is noise-dominated at this scale (Singer W sits
at the median), so the finite W numbers are supporting color only — the
decisive kill for (a) is the mean-spacing transfer, not the replay.

## 5. Lean spec

`research/sidon-three-defect/ForcedWindowFunctional.lean` — prelude-only,
no imports, elaborates with plain `lean` (Lean 4.35.0-rc2,
11acb17ec6b07a8f9e9173e6845197929540936b; receipt in
`forced-window-functional-lean.log`): exit 0, 0 errors, exactly 6 sorry
warnings, one per SPEC. 6 SPEC theorems (stated, `sorry`):
`window_forced_SPEC`, `fillingCost_lower_SPEC`, `fillingCost_upper_SPEC`,
`seamGap_uniform_SPEC`, `triple_counting_SPEC`, `triple_forcing_SPEC` (all
`[sorryAx]` only). 4 PROVED `example`s (by `decide`): η-equality with
different triple patterns; Singer η = [0,0,0] and F = 0; F([0,1,2]) = 1;
`seamGap 1 1 0 = 1`. 2 PROVED assemblies: `transport_comparison`
(axioms `[propext, Quot.sound]`), `rigidity_assembly` (no axioms). A Mathlib
port is mechanical (Finset sums, Rat scaling); `import Init` breaks instance
resolution in this toolchain and Mathlib is out of scope for a definition
pin, so the spec stays prelude-only by design. (Caveat found while pinning:
`ℕ`/`ℤ` notations are Mathlib-only and unknown to prelude Lean — the spec
uses `Nat`/`Int`.)

## 6. Sources and status

- DZ discipline: `~/workspace/alpoge-statements/definition-zero/DEFINITION-ZERO.md`,
  `tracks/T1-FINGERPRINTS.md` (fingerprints necessary-not-sufficient; T-CIRC).
- Blocked implication + UBI: UNIFORM-BULK-INVERSE.md (b6074f8) — moving bulk
  windows uniform, largest empty interval o(N^{3/4}), gap cost ≥ 15δ⁵/2048;
  replay 2,721,180 brackets, 45,606 empty-window controls. Written, not
  Lean-certified.
- Mean-spacing transfer: MEAN-SPACING-TRANSFER.md (8b6283e) — pair law
  min(s,1)ds, variance curve v(t), jittered-lattice control; four finite
  lemmas Lean-checked in MeanSpacingLedger.lean; limiting argument written.
- Transport/flux: TRANSPORT-FLUX.md (f875665) — F(B) = W₁(η⁺,η⁻) = Σ|J(t)|,
  LB-1, LB-0 (8.5255e-13), Gap 1 (~7.5 orders, 3.32e7), Gap 2 (7.07e-6),
  C2L open, Uniform Insertion-Cost Lemma open. Written + exact replay.
- Defect-transport contradiction: DEFECT-TRANSPORT-CONTRADICTION.md (7b9688f,
  PR #52 open) — isolation closes (≥ (1/4−o(1))q), bulk capacity bottled
  (seam cap factor 2; generic bulk Θ(q²)).
- Pairing: DEFECT-TRANSPORT.md + DefectTransport.lean (eb65857) — P = T + 2Q,
  Lean-checked, standard axioms; replayed over 10,262 sets.
- Cluster budget: BULK-CLUSTER-BUDGET.md (e3c1f8a) — Σα² ≤ 1, endpoints spend
  it all; equality forces hole-filling at every scale.
- Critical vacancy: CRITICAL-VACANCY-BUDGET.md (b6c2ea7) — interior gaps
  ≤ (2√2−2β−1/2000+o(1))m^{3/2} under saturated endpoints.
- Deletion star: DELETION-STAR.md — one deletion clears arbitrarily many
  conflicts; local counting invariants cannot bound the defect.
- Three-defect identity: SidonDefect.lean — M[1+a(k−1)/H]−k² = 2MD+MV+B(2k+B),
  Lean-checked (scalar step).
- Single-insertion rigidity: 2.53% deletion floor (written only).
- Frobenius: CORRECTION to the brief — the Frobenius route DOES extend beyond
  q^{5/4} (28b8d52, bootstrap to the q^{3/2} terminal wall); the brief's
  "cannot pass q^{5/4}" is stale. Fixed characteristic throughout.
- Endpoint realizability: ENDPOINT-REALIZABILITY.md (8563c26) — both endpoint
  profiles CAN coexist; endpoint shape alone cannot force a better bound.
- HZ quantitative inverse penalty: e100e95 — first-cell occupancy forces
  2c² ≈ 1.015616 > 1 vs budget 1.0; penalty 8.5255e-13.
- No improved Erdős #30 bound is asserted. No Palomar submission. No flagged
  content processed. No upstream formal-conjectures PRs. No money, no external
  messages.

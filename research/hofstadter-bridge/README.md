# Hofstadter Bridge Daddy — capture the loop in a bottle

Sven, Dec. 11, 2026, 19:57 CST. Doctrine / synthesis only.
No theorem is claimed here. No proof status is created, transferred, or
inherited by anything in this directory.

> One mirror, many reflections. The reflections become part of what the
> mirror reflects.

> The Hofstadter Bridge Daddy is the bridge that learns how to build
> bridges by reading itself.

## 1. The extension

Old loop:

```text
Pyramid → Bridge → Clone
```

New loop:

```text
Pyramid → Bridge → Clone → Reflect → Reconstruct → Pyramid′
```

- **Pyramid.** A wide lemma base narrowing to one stated apex theorem.
  Spec first: exact statement, exact hypotheses, gap as a formal claim.
- **Bridge.** An exact lemma connecting two pyramids. A bridge is real
  only when its statement is pinned: what crosses, under which
  hypotheses, at what cost. A proposed bridge is a target, not a result.
- **Clone.** Transport the proof *plan* across the bridge into new math.
  **The clone inherits the proof plan, never the proof status.** Every
  hypothesis must be re-discharged on the far side, in the far side's
  own auditable dependency closure.
- **Reflect.** The system studies its own bridges as objects: which
  bridges held, which were killed, which hypotheses actually crossed,
  which step types preceded mechanism-level closure, which analogies
  were false friends. Reflections (ledgers, matrices, audits, mirrors,
  kill records) become inputs to the original structure.
- **Reconstruct.** Use the reflected structure to propose stronger
  bridges and re-rank the frontier — then subject every proposal to the
  same gates as any other claim: exact statement, adversarial test,
  Lean exit 0 + standard axioms before anything counts as proved.

Recursion with self-reference, not mere repetition. The loop crosses
levels of abstraction — theorem, proof plan, bridge, ledger of bridges,
policy for choosing bridges — and returns to the theorem level with a
better-ranked obligation. That return is the whole point; a reflection
that never changes the next obligation is decoration.

## 2. What the loop may and may not carry

The loop carries **discovery machinery**, never **certification**.

| Carried across Reflect → Reconstruct | Never carried |
|---|---|
| Proof plans, skeletons, definitions | Proof status |
| Hypothesis checklists (crossed / owed) | "It worked over there, so it holds here" |
| Kill records and exact obstructions | Credit for rows as mechanism wins |
| Step-type statistics, with bias labels | Stationary-distribution mysticism |
| Candidate analogies, labeled candidate | Equivalence by resemblance |
| Ranking policy, frozen before testing | Post-hoc ranking tuned on the test set |

Formal statement of the guardrail: if `status(B)` is the certification
status of a bridge `B` (proved / conditional / computational / written /
proposed / killed), then for any clone, reflection, or reconstruction
`B′` derived from `B`,

```text
status(B′) is earned only by B′'s own auditable closure.
status(B) contributes exactly zero to status(B′).
```

Shared premise is accounting. Shared explanation requires the exact
bridge lemma. Resemblance is a search heuristic, not a lemma.

## 3. Candidate analogies — not equivalences

These are structural analogies that suggest where to look. None is an
established mathematical equivalence, and none may be cited as one.
Each row names the test that would promote it from analogy to bridge.

| Domain | Reflection mechanism | Promotion test (analogy → bridge) |
|---|---|---|
| Gödel | Mathematics encoding statements about mathematics | Already a theorem, in its own domain. It licenses no transfer to ours; it is the exemplar of level-crossing done with exact encoding, not a premise. |
| Hopf geometry | Multiple fibers represented through a common base | An exact fiber/base statement in the target problem (e.g. Seifert-fiber holonomy vs. checkerboard winding: one holonomy lemma, stated and checked), not the word "fiber" appearing twice. |
| Consciousness | A cognitive system modeling itself | No promotion test available to us. Analogy only; excluded from the ledger as a bridge candidate. |
| AI | A reasoning system examining its own reasoning | Operational only: does the self-examination change the next obligation and survive the frozen-sampler test (§5)? If not, it is narration. |
| Proof discovery | Bridges becoming objects of investigation | This document's loop, gated by §5: reflected policy must beat uniform and hand ranking on unseen obligations at equal compute, scored by certified closures / whole routes ruled out. |
| Physics | A physical subsystem representing the universe containing it | A stated model with a falsifiable prediction and hidden-dial audit (cf. Poincaré-sphere EM: construction pure classical math, particle claim fake as stated; matter-as-machine: kinematics pure by construction, QM derivation fake as stated). |

Rule: an analogy enters `LEDGER.csv` only with `status=candidate-analogy`
and a named promotion test. It leaves that status only by passing the
test, never by accumulating resemblances.

## 4. Exemplar already running: mirrors

One mirror, many reflections — literally, and with the guardrails
already enforced by construction:

- Canonical: `Svyable/geek-to-me` → https://svyable.github.io/geek-to-me/
- Reflections: `Svyable/geek2me` → https://svyable.github.io/geek2me/
  and `Svyable/g2m` → https://svyable.github.io/g2m/
- System: `Svyable/pages-mirror-system` (one-way canonical → mirrors).

Why this is the loop in miniature:

1. **One source of truth.** Edit canonical; every reflection updates.
   Reflections never write back. Two-way sync was rejected: divergent
   histories, conflict loops, no canonical truth.
2. **Reflections become inputs — at the right level.** A reflection's
   existence feeds back as configuration (one row in
   `.github/pages-sites.json` per URL) and as telemetry (sync runs,
   byte-identical HTML checks, canonical tags). It does **not** feed
   back as content authority. That is exactly Reflect done safely:
   the reflection changes the system's structure, not its truth claims.
3. **Status is not inherited by resemblance.** A reflection serving
   byte-identical HTML is verified by hash/sync proof per reflection,
   not assumed because the canonical is live. Each reflection earns
   its own green check.
4. **Rollback is one revert** on canonical, propagated everywhere —
   the kill record propagates like a result does.

Mathematical translation: ledgers and matrices are reflections.
They may re-rank obligations and rewrite policy. They may not certify
theorems. Canonical truth stays in the Lean closure at an exact commit.

## 5. Step-matrix feedback — the Reflect operator, made exact

The step-matrix is the first Reflect operator we already built:
106 coded move instances, 49 episodes, 88 observed transitions,
18 right-censored rows (still-running / blocked / vacuous excluded
from denominators, never counted as success or failure). Empirical
matrix in exact rationals; smoothed predictive matrix (Dirichlet
α = 1/10) used only to rank next moves — smoothed entries are not
evidence. Absorbing states CERT / KILL / REG; mechanism scope = 100,
row-batch = 5, no closure = 0; M18 earns one mechanism-level credit,
not 1,338 row wins.

The loop, closed explicitly:

```text
move log → step-matrix → ranked next obligations → moves → move log
   ↑                                                        │
   └──────────────────── Reflect ───────────────────────────┘
```

Anti-circularity gates, without which Reflect degenerates into the
system admiring itself:

1. **Log the starting obligation, why chosen, what actually closed.**
   A matrix that describes what was tried most is bookkeeping; the
   matrix must predict what to try next.
2. **Censoring stays explicit.** Still-running is not proved, not
   falsified. Fast closures are overrepresented; say so every time.
3. **Selection bias is named, not averaged away.** The sample is
   hand-directed / argmax / tap, success-heavy, Collatz-heavy.
   Exact fractions preserve arithmetic, not representativeness.
4. **Frozen-sampler test.** Freeze the reflected policy; run it on
   unseen obligations against uniform sampling and hand ranking at
   the same compute budget; score by certified obligations closed or
   whole routes ruled out — not steps generated. Batch certificates
   and whole-class theorems get different credit (mechanism ≫ rows).
   Until this test is run, the matrix is a ranking heuristic with a
   bias label, not a validated policy.
5. **Every failed attempt leaves a constraint** the next attempt
   cannot ignore (adversarial constraint loop). Reflection that only
   records successes is a mirror that flatters.

## 6. The bridge ledger

`LEDGER.csv` is the self-study record: one row per bridge, with
hypotheses crossed vs. still owed on the far side, exact status, and
the next flip lemma. `validate_ledger.py` checks the schema and the
guardrails mechanically (status vocabulary, no row claiming inherited
status, candidate analogies carrying a promotion test, killed bridges
carrying the exact obstruction). Run:

```bash
python3 research/hofstadter-bridge/validate_ledger.py
```

Ledger discipline:

- A row is added when a bridge is *proposed*, not when it succeeds.
  Killed bridges stay in the ledger with their obstruction; deleting
  a kill is deleting the reflection the loop learns from.
- `hypotheses_crossed` and `hypotheses_owed` are both mandatory.
  A bridge with an empty owed column and status other than `proved`
  is a lie the validator rejects.
- Status vocabulary is closed: `proved`, `conditional`,
  `computational`, `written`, `proposed`, `candidate-analogy`,
  `killed`. "Essentially proved" is not a status.
- The ledger itself is a reflection: it may re-rank the queue.
  It certifies nothing.

## 7. Reconstruct — what changes Monday morning

1. Every new bridge proposal gets a ledger row at proposal time,
   with promotion test / flip lemma named before work starts.
2. Every clone states, in its PR, hypotheses crossed vs. owed —
   inherited plan, zero inherited status, in writing.
3. Step-matrix policy stays frozen until the frozen-sampler test;
   new moves keep appending to the log with censoring explicit.
4. Analogy rows (Hopf/Seifert holonomy, Alpöge higher definition,
   Wan cellwise energy) are hunted only through their promotion
   tests, one exact lemma each.
5. Mirrors pattern is the template for any new reflection surface:
   one canonical, one-way propagation, per-reflection verification,
   feedback as config/telemetry only.

## 8. The bottle

Capture the loop in a bottle means: the loop is now an object with a
schema, a ledger, a validator, and a falsification test — not a vibe.
If the frozen-sampler test fails, Reflect is demoted to bookkeeping
and we say so in this file. If it passes, the bridge that builds
bridges has earned its first certified component: not a theorem about
numbers, but a measured improvement in how theorems get found.

Either way, proof status is never inherited. The mirror reflects;
Lean decides.

## 9. Upstairs (Dec. 11, 20:01 CST)

`UPSTAIRS.md` explores candidate coordinates above GRH / ZFC /
Collatz: typed (symmetry action, curvature/strength poset,
singularity budget, reflection rank), read in spectral, logical,
and dynamical shadows. Wrapping made exact (2-adic shift; symmetric
profinite analogy killed), circle-vs-square as curvature
concentration, Mandelbrot overlap symbolic only, spectral
self-reference killed, million-line Lean point bounded by Goedel
II. Nine promotion tests, three auditable now (character-sum
coefficients, pressure roots, absoluteness encodings). No
equivalence claimed; ledger rows B16-B21 candidate-analogy/killed.

## 10. Reflect Dec. 23, 2026 — incidence ledger (460 / 650 / 539)

`incidence-ledger/` is the first Reflect pass over three live lanes.
Extracted shape: a weighted bipartite incidence ledger read three ways
— averaging to a cheap site (460), overflow/cap to elimination (650),
token cap to forced expansion (539). Exact label: certified classical
bookkeeping interface, clone-plan only; ledger row B23, status
proposed. The shared win was definition-first token choice
(proper-only, middle-third profile, cofactor), not the accounting.
Promotion test and per-lane owed hypotheses/falsifiers are in
`incidence-ledger/README.md`; next flip is 650 claims 1–3 in Lean.
No proof status moves between lanes.

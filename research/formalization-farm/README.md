# Formalization farm — Mira-velocity pipeline (mechanism, not row count)

Sven, Dec 11 2026: catch Mira Leung's velocity (38 Palomar entries;
Erdős 1201 registered `PALOMAR-2026-12-12-000012` in hours, 10 Lean
modules, human-directed Gemini workflow) **without** dropping the
gates: novel-or-gtfo for resolutions, free variants welcome for the
registry, Lean-first QA automatic, Palomar clicks stay Sven's.

Credit rule (M18): one mechanism-level credit for the pipeline.
Rows it later produces earn their own status only by passing every
gate below; the pipeline transfers zero proof status to any row.

## The pipeline (7 stages, each with a kill gate)

1. **Target selection.** Scan formal-conjectures for statements that are
   `research solved` (or a named solved variant), still `sorry`, with
   **no** `formal_proof` link, and **no** existing Palomar entry for
   that exact statement (registry dup check). Rank by leverage:
   classical proof length, Mathlib proximity (definitions already
   exist?), skeleton reuse from a merged Svyable repo. A target whose
   only known proof needs an unformalized deep input (Green–Tao class)
   is parked, not farmed. `farm_gate.py` encodes this gate.
2. **Statement pin.** Byte-match the fc statement at a pinned upstream
   commit; record commit + file + theorem name in the PR body.
   A statement that cannot be pinned exactly is not a target yet
   (Lamport). Variants are named as variants — never dressed as the
   parent problem.
3. **Skeleton clone.** Clone the nearest certified Svyable skeleton
   (comparator.json, formalization.yaml, CI verify workflow, axiom
   audit step). Clone inherits the plan, never the status: every
   hypothesis that crossed is listed, every proof obligation is
   re-earned in the new repo.
4. **Lean cook.** Parallel burners, one target each, definition-first.
   Largest first-principles core that certifies now, committed before
   prose. Automation tactics before LLM calls; Lean errors are the
   repair signal (ulam.ai loop); dead states are not re-explored.
5. **QA gates (automatic, no Sven ask needed).** All must hold at the
   exact head: local build exit 0 with `-DwarningAsError`; zero
   reachable `sorry`; `#print axioms` subset of
   {propext, Classical.choice, Quot.sound}; checker with positive,
   falsifier (smallest input that must be rejected), and boundary
   controls, passing under `python3` **and** `python3 -O` (explicit
   raises, never bare `assert`); independent re-derivation of any
   numeric example; exact-head CI green + mergeable; labels exact
   (PURE / CLAIM / written / computational / conditional).
6. **Packaging.** comparator.json + formalization.yaml declare exactly
   the compared theorems — no more (the 517 lesson: declaring extra
   theorems breaks replay), no fewer. Exact-commit replay green.
   Form values pre-filled in the PR body: repo, commit, comparator
   path, yaml path, blank existing-ID for a new entry.
7. **Click batching.** Click-ready rows queue in one ledger; Sven
   clicks a batch in one session (target: 10/session, ~15 min).
   Submission is never automated and never implied by a merge.
   Registry count is not the objective — a batch is only as good as
   its weakest gate audit.

## Throughput — honest math

Mira: 38 registered. Sven: 4 registered (1218 variant, 514, 514(ii),
+1) plus click-ready/near-ready rows already in hand (1168 resubmit
package, 517 Fejér snapshot, 675 squarefree now merged to main,
650 Selfridge pending exact-head CI, 30 bundle held by Sven's call).
Call it **4 registered + ~4 clickable = 8** before the farm fires.
Gap to 38: **~30 rows**, and Mira is still moving (1201 landed in
hours; five entries overnight Dec 10).

Per free-variant target, observed Svyable cycle times tonight:
statement pin + skeleton ≈ 15 min, Lean cook 1–3 h (classical proof,
Mathlib-close), QA + packaging ≈ 30 min, CI queue is the wildcard
(tonight: minutes to >1 h queued). With 6 parallel burners the
cook stage is not the bottleneck — **QA audit and Sven's click
batch are**. Realistic yield: 30–50% of started targets reach
click-ready (rest park on a deep input, a dup, or a statement
mismatch — each park leaves a constraint in the ledger).

- Pessimistic: 3 click-ready/day → gap closes in ~10 days if Mira
  stops; never if she holds 5/day.
- Base: 6–8 click-ready/day after a 2-day ramp (skeleton library +
  dup-check automation) → parity in ~5–6 days against a moving
  target adding ~3/day.
- Optimistic: 12/day → parity in ~3 days. Requires CI queue relief
  (fewer, larger verify jobs; cancel superseded runs — tonight's
  CANCELLED/QUEUED pileups on erdos-460 are the tax).

The flip is not more burners. It is (a) the dup/statement scan
automated so no burner cooks a taken target, (b) one skeleton that
makes packaging a copy, not a craft, and (c) click batching so
Sven's 15 minutes converts 10 rows at once. That is the mechanism;
the rows are receipts.

## Files

- `farm_gate.py` — executable gate: candidate JSON in, ranked
  click-ready / parked-with-reason out. Self-test controls included
  (positive, falsifier, boundary); passes `python3` and `python3 -O`.
- `FarmGate.lean` — core-only Lean 4.36.0 formalization of the gate
  logic: a Palomar dup blocks eligibility, click-ready implies
  eligible, and filtering never inflates the count (no row-count
  credit from bookkeeping). Standard axioms only.
- `candidates.example.json` — schema example with one row per outcome.

# FC top-25 attacks — Cluster D (Erdős combinatorics / geometry / analysis / set theory)

Setup date: 2026-12-16. Source list: Sven's ranked FC sorry list,
`google-deepmind/formal-conjectures@599cfdfc8758de33186b134b3da34563305b7e9c`
(2026-12-07). Every statement below was re-read at that pin via the GitHub API
(`FormalConjectures/ErdosProblems/{321,283,652,241,1186,1026,1168,188,513,590,819}.lean`)
and spot-checked against live FC `main` at `498eb19b85f3` (2026-12-16 12:51 UTC).
Live main has since added `formal_proof` links on several variants (1186
van-der-Waerden/probabilistic, 1026, 188 nonempty/estimate, 513 upper bound
`31/50`, 590 Specker variants); no headline category changed.

## The one-sentence verdict

Impact rank is not attack rank: of the 11, four headlines are **research
solved** (283, 652, 1026, 590 — transport/audit targets, not discovery), five
are **open value questions with `answer := sorry`** (321, 1186, 188, 513, 819 —
the exact FC statement is definitionally loaded and cannot be "proved" until
the answer is known; the attackable content is the bounds/variants), and only
two are clean open conjectures (241 generalization, 1168). Sven adjacency is
real on 241 (Sidon/B₃), 1168 (existing lane), 513 (existing lane), 819
(Sidon sums), 321 (distinct subsums ↔ Sidon-type counting); it is candidate
analogy only on 652/188/1186/1026.

## Ranked matrix (leverage = one lemma flips a named obligation)

| Rank | Target | FC category at pin | Exact status | Sven adjacency | Smallest flip lemma | Label of flip |
|---|---|---|---|---|---|---|
| 1 | #10 Erdős 241 generalization `BoseChowlaConjecture r`, r≥2 | research open | Open for r≥3; r=2 solved (Erdős 30). Lower Bose–Chowla, upper Green (7/2)^{1/3}, White μ₂ | **Exact bridge**: Sven Sidon/B₃ lane; r=2 is Erdős 30, r=3 upper is Green B₃ | Counting bound `f N r` API: r-sum count ≤ rN ⇒ `|A|^r ≤ r!·rN`-type polynomial upper bound, all r, from FC `f` def | THEOREM (classical, formalization) |
| 2 | #9 Erdős 652 `Tendsto alpha atTop atTop` | research solved | Solved: α_k = Θ(√k) (Elekes upper, Mathialagan lower); FC sorry | Candidate analogy: distinct distances ↔ Sidon difference counting; no exact bridge lemma yet | Reduction core landed here: `c√k ≤ α k` eventually ⇒ `Tendsto α atTop atTop`; then Mathialagan `kth_lower_bound` ⇒ headline | THEOREM (reduction, classical) |
| 3 | #20 Erdős 1168 `¬ CardinalCountableColorRamsey (ℵ_(ω+1))` | research open | Open in ZFC; under GCH solved (EHR65). Sven: cofinality colouring e proved, pair colouring c lift paper-only, registration unconfirmed, do NOT submit transversal yaml | **Exact, existing lane** | Lean the block/shift lift e→c (paper-only step), or discharge `2^ℵ_ω = ℵ_(ω+1)`-only hypothesis version | THEOREM (conditional, labeled) |
| 4 | #25 Erdős 819 `f ~ answer` | research open, question value | Open; Erdős–Freud (3/8−o(1))N ≤ f ≤ (1/2+o(1))N; FC upper variant already proved in-file, lower sorry | **Exact bridge**: A+A sumset, Sidon-adjacent; Kleitman/matching extremal counting | Erdős–Freud lower bound construction formalization (3/8), or sharpen upper constant below 1/2 | THEOREM classical / candidate-novel if constant moves |
| 5 | #4 Erdős 321 `R N = answer N` | research open, question value | Open; Bleicher–Erdős iterated-log bounds both sorry in FC | Exact-ish: distinct reciprocal subsums, Egyptian/Sidon counting; 460 reciprocal lane is analogy, not bridge | Elementary counting upper bound `2^{R(N)} ≤` subsum range/denominator bound; or Bleicher–Erdős lower construction skeleton | THEOREM (classical) |
| 6 | #13 Erdős 1186 `δ =Θ answer` | research open, question value | Open order of δ_k; δ₃ ∈ [1675/32768, 117/2192] PRS08; vdW δ_k>0, probabilistic δ_k ≤ 1/((k−1)2^k) | Candidate analogy: Ramsey/AP counting, matching LP-dual method may transfer to δ₃ flag bounds — analogy until exact lemma | Probabilistic upper bound formalization (expectation over colourings) from FC `monoCount`/`δ` defs | THEOREM (classical) |
| 7 | #17 Erdős 1026 `IsGreatest admissibleConstants 1` | research solved | Solved: c=1, Tidor–Wang–Yang/Wagner; weighted Erdős–Szekeres formalized externally (Aristotle, plby/lean-proofs) | Candidate analogy: monotone subsequence ↔ Ramsey; no Sven lane | Transport/audit external weighted-ES proof; derive `IsGreatest` from it + Cambie upper construction | THEOREM (transport, classical) |
| 8 | #7 Erdős 283 `∀ p, Condition p` | research solved | Solved (GPT-5.5 Pro via Price, stronger α version); Lean formalization external (Shashi456, Opus/GPT); Graham p=X external too | Analogy: Egyptian reciprocal partitions ↔ 460/321 reciprocal sums; no exact bridge | Audit/transport external proof against FC `Condition`; check statement match (Fin (k+1) encoding, eventually over ℤ) | THEOREM (transport) or FALSIFIER if mismatch |
| 9 | #23 Erdős 590 `OrdinalCardinalRamsey (ω^ω) (ω^ω) 3` | research solved | Solved Chang 1972; Lean formalization external (plby/lean-proofs); Specker ω² and ω^n n≥3 false variants | Exact adjacency: ordinal Ramsey ↔ 1168/1218 partition calculus lane | Transport/audit Chang formalization; formalize Larson short proof skeleton or Specker false variant | THEOREM (transport, classical) |
| 10 | #22 Erdős 513 `maxTermConstant = answer` | research open, question value | Open; Clunie–Hayman ≤ 2/π−c, >4/7; Sven lane: lower 0.58507881967451358 certified by others (Palomar 2026-12-14-000032), live FC upper 31/50 formal_proof | **Existing lane** (514-adjacent entire functions) | Reproduce/beat lower-bound construction in Lean, or audit 31/50 upper transport | THEOREM classical / candidate-novel only if bound moves |
| 11 | #21 Erdős 188 `IsLeast s answer` | research open, question value | Open; 5 ≤ M ≤ 10^7 (Juhász / EGMRSS); nonempty+estimate formal_proof on live main | Candidate analogy: unit-distance/AP geometry; Ramsey R(5,5) lane is analogy | Upward-closure API for `s` + Juhász M≥5 finite obstruction formalization | THEOREM (classical/API) |

## Dispatch order

1. **241 counting API** (all-r polynomial upper bound from FC `f`) — feeds Sven's B₃ lane, exact bridge, certifiable now.
2. **652 Mathialagan lower bound** — reduction core already landed in this PR; the remaining obligation is one named classical theorem.
3. **1168 e→c lift in Lean** — existing lane, paper-only step is the wall; never dress conditional as unconditional.
4. **819 Erdős–Freud lower bound** — Sidon-adjacent construction, constant 3/8 is the falsifiable target.
5. **1186 probabilistic upper** and **321 counting upper** — expectation/counting formalizations, classical.
6. **Transports 1026 / 283 / 590** — audit external formalizations for statement match before any claim; credit donors, no novelty.
7. **513 bound audit**, **188 API + Juhász obstruction** — parked behind the above; value questions, bounds only.

## Certification bar (all targets)

Exact FC statement pinned at `599cfdfc` (re-pin before dispatch; live main moves).
Lean exit 0, `-DwarningAsError`, zero sorry/admit/native_decide in landed core,
`#print axioms` ⊆ {propext, Classical.choice, Quot.sound}, positive + falsifier +
boundary controls, checker survives `python3 -O`. Auto-merge own-repo exact-head
green scope-clear no-hold PRs only. Palomar submit, FC upstream PR/comment,
Postprint/arXiv, external messages: Sven's explicit per-action yes. Novelty
language only after prior-art audit; classical formalization and transport are
labeled as such. Clone inherits the plan, never the proof status.

## Landed flip core (this PR)

`ClusterDCore.lean`: `tendsto_of_sqrt_le` + `tendsto_of_order_sqrt_lower`
(Erdős 652 reduction, classical). Certified locally 2026-12-16 against cached
Mathlib oleans (Lean 4.36.0): `lean -DwarningAsError=true ClusterDCore.lean`
exit 0, `#print axioms` = [propext, Classical.choice, Quot.sound] for both
theorems, zero sorry/admit/native_decide. Narrow imports only
(`Mathlib.Analysis.Real.Sqrt`, `Mathlib.Order.Filter.AtTopBot.Archimedean`,
`Mathlib.Topology.Algebra.Order.Field`); full `import Mathlib` timed out under
local CPU contention and is not needed. CI in this repo has no Mathlib lake
project, so CI runs `check_cluster_d.py` (positive/falsifier/boundary, also
under `python3 -O`) and a no-sorry grep; the Lean certification above is the
local exact-head evidence, labeled as such — not CI evidence.

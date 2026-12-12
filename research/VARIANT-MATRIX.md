# Variant Matrix — Erdős Portfolio (variant-level)

**Date:** 2026-12-09/10, refreshed 2026-12-10 17:30 CST. **Scope:** top 10 problems — 514, 1218, 1168, 30, 460, 517, 881, 820, 855, 985.
The coverage table counts 75 tracked variant units; the ten detail tables have 74 data rows because some rows group declarations. Every fact below was read firsthand from live sources by five parallel
researchers (plus the coordinator's own firsthand read of the 1168 package at 6f86db4);
nothing here is copied from the Dec 9 chat matrix or from memory notes. **Dec 10 17:30 refresh:** 517 `fejer` proved (PR #26 merged, replay green at 223ae00f) — Svyable-proved 44 → 45; 1168 submitted (verification passed, review queued, NOT registered); 514(ii) still unregistered; 1218 BNTP PR #14 still open; 985 PR #5 opened; Mira overnight entries + fc 930 PRs #27/#28 noted outside the scoreboard.

**Sources:** `teorth/erdosproblems` `data/problems.yaml` (raw GitHub, md5
`cad15efef5f57aeaf2d98eb9cf74f4e9` — identical across all fetches);
`google-deepmind/formal-conjectures` main (fc = formal-conjectures, DeepMind's Lean
statement library; a `theorem … := by sorry` there is a *statement*, not a proof);
Palomar registry JSON at `data.palomar-registry.org` (`entries/<ID>-v1.json`, `api/v1/results`,
`recent.json`, `feed.xml` — the HTML entry pages are JS-rendered and return only a shell);
Svyable repos at the SHAs stated (verified live via `gh api` + fresh clones). A live fifth source for constants with exact certificates is `teorth/optimizationproblems` (Tao's optimization-problem catalog, repo-backed; page `teorth.github.io/optimizationproblems/constants/5a.html`, data in `constants/5a.md`).

**How to read the status columns.** `teorth` = Tao's database entry (informal status /
formal_status / formalized fields — see "Source disagreements": these fields contradict
each other inside several entries). `Palomar` = registered entry ID + submitter, or NONE.
`fc` = state in formal-conjectures main (`sorry` / `linked → ID` / `proved` / absent /
open PR). `Svyable` = our repo + commit + proof state. **"Proved" in this inventory means proof source is present without a reported `sorry` in its Solution path; it is not an independent verification label.** Use the exact-head CI or registry links where shown. `sorry` tokens inside
`*Challenge.lean` files are Palomar-design statement placeholders, not proof gaps.

**Palomar NONE caveat.** No full-registry enumeration endpoint exists
(`index.json` / `all.json` / `entries.json` all 404). A NONE below means "no entry found
by all checkable means" (recent-200 list, API search, feed, web search, repo statements),
not a proven negative — except where the registry API itself returned 0 results for the
exact query, which is noted.

## Coverage summary

Variants counted as the problem's own variants (fc variants + Svyable-only named
variants + non-fc variants where they are the live target). "Palomar-covered" counts
variants with a registered entry (any submitter). "Svyable-proved" counts variants
proved in our repos (0 sorry in Solution path), whether submitted or not.

| Problem | Variants | Palomar-covered | Svyable-proved | Headline |
|---|---|---|---|---|
| 514 | 6 | 5 (000043 + 000076) | 6 (incl. (ii), re-submitted, mechanical verification passed) | (ii) proved; repair PR #2 MERGED; new submit aa6bc7e re-submitted Dec 10, verification run 48435877059 passed |
| 1218 | 5 | 4 (000069) | 4 | Main GCH/strong-limit statement open everywhere |
| 1168 | 19 | 0 (submitted, not registered) | 18 | 18/19 proved, 0 registered; SUBMITTED Dec 10 21:48:29Z, verification run 48655491990 PASSED, automated review queued |
| 30 | 10 | 3 (000061 + 000049, others') | 2 (erdos_turan unsubmitted; lindstrom not re-registered) | Hou–Zhao attack has real PRs, certs to γ = 0.94284 (second-best; catalog best 0.942809048611) |
| 460 | 11 | 0 | 7 (proper-only package + oscillation) | Full divergence has no Lean theorem at all |
| 517 | 5 | 0 | 4 (finite-order family + Fejér) | `fejer` PROVED Dec 10 (PR #26 merged 8276a8b); replay green at 223ae00f; Palomar submission pending Sven's click |
| 881 | 4 | 3 (000017 + 000121, others') | 0 (k=12 assembly-incomplete) | k=12 per-level bound is a sorry; BEL/LEV/LOW/PLANT absent from repo |
| 820 | 8 | 1 (000072, Mira Leung) | 2 (H_spec transplant; log-log lower half conditional) | Entry exists but fc + teorth are stale, no link; `erdos_lower` in free-variant farm batch 1 (in flight) |
| 855 | 3 | 0 | 2 (both RH variants, RH-only) | SchoenfeldPi conditionality gone at head; no CI on main |
| 985 | 4 | 0 | 0 (17 sorries) | Bach Lemma 1 + grh_import blockers; PR #5 "Robin omega caps" opened Dec 10; `erdos_985` + `two_three_five_primitive_root` in farm batch 1 |
| **Total** | **75** | **16** | **45** | Coverage is the sum of the per-problem rows, not a count of entry IDs. |

## 514 — dominating number / entire functions

teorth: status `open`, last_update 2025-08-31; informal `open`; formal `unformalized`;
formalized `no` (2025-08-31); forum posts 18; tags `[analysis]`; prize `no`. **Stale** —
predates both Dec 8 registrations. fc: **no `514.lean` in fc main** (live HTTP 404).
The statement lives in open upstream PR #8514 (author Svyable, head branch
`Svyable:erdos-514`, head SHA `67b074bffa77ba821369811ab7cf0997212e47db`,
"Fix Palomar proof-link linter for Erdős 514(iii)", labels `erdos-problems`,
`awaiting-author`, `formal-proof`; Build check success on head). Head file is 268 lines;
proved test theorems include `maxModulus_const`, `isPathToInfinity_ofReal`,
`exp_div_pow_along_ofReal`, `not_transcendental_polynomial`, `not_exists_path_id`,
`not_exists_fast_path` (proved API lemma), `parts.i_of_not_polynomial`.
Definitions: `IsPathToInfinity`, `maxModulus`, `IsOfInfiniteOrder`,
`HasFiniteOrderOnAsymptoticPaths`.

| Variant | Hypothesis | Thresholds / bounds | Palomar | fc | Svyable |
|---|---|---|---|---|---|
| `erdos_514.parts.i` — Boas escape path | ZFC; `f : ℂ → ℂ` entire (`Differentiable ℂ f`) + `Transcendental ℂ[X] f` | ∃ path `γ` to ∞ with `‖f(γ t)/γ t ^ n‖ → ∞` for **every** `n : ℕ` | **000043** (Sven), compared as `Erdos514.erdos_514.parts.i` | PR #8514 head: `sorry`, `formal_proof` → 000043 | erdos-514 main head `a1ee9f5`: Solution.lean 0 sorry; part (i) imported from HongJin HE (attributed, `Erdos514/ImportedPartI/`) |
| `erdos_514.variants.hayman` — Hayman envelope | ZFC; same `f` hypotheses | ∃ transcendental entire `f` with `maxModulus f → ∞`, `IsOfInfiniteOrder f` (`∀ C, ∃ᶠ r, exp(r^C) < M(r)`), `HasFiniteOrderOnAsymptoticPaths f` (`log‖f‖ ≤ ‖z‖^C` on every path where `f→∞`) | **000043**, compared as `Erdos514.erdos_514.variants.hayman` | PR #8514 head: `sorry`, `formal_proof` → 000043 | erdos-514 main: `parts_iii_of_hayman`, `not_parts_iii` proved (0 sorry in Solution.lean); `CardinalSolution.lean` proves `radial_envelope` |
| `erdos_514.parts.iii` — power comparison (negative) | ZFC; universal over all transcendental entire `f` | `¬ ∀ f, … ∃ ε > 0, ∃ γ, ‖f(γ t)‖ / M(‖γ t‖)^ε → ∞` — no `ε>0`, no path gives divergent quotient vs `M(r)^ε`, for at least one transcendental entire `f` | **000043**, compared as `Erdos514.erdos_514.parts.iii` | PR #8514 head: `sorry`, `formal_proof` → 000043 | erdos-514 main: `not_parts_iii` proved via `not_exists_fast_path`; 0 sorry in Solution.lean |
| `erdos_514.variants.fixed_comparison` — single universal comparison Φ | ZFC; Φ chosen **before** `f` (quantifier order differs from parts.iii) | `¬ ∃ Φ : ℝ → ℝ, Tendsto Φ atTop atTop ∧ ∀ f, … ∃ γ, ‖f(γ t)‖ / Φ(M(‖γ t‖)) → ∞` | **000043**, compared as `Erdos514.erdos_514.variants.fixed_comparison` | PR #8514 head: `sorry`, `formal_proof` → 000043 | erdos-514 main: `not_exists_universal_comparison` proved; 0 sorry in Solution.lean |
| Cardinal / dominating-number classification (extension of (iii), **not** an fc variant name in PR #8514) | ZFC; no GCH | Minimum cardinality of a fixed family of divergent comparisons, member + escaping path selectable **after** `f` is given, **equals the dominating number 𝔡**; one `f` defeats every member of any smaller family on every escaping path, and every positive real power comparison | **000076** (Sven), source `Svyable/erdos-514-palomar @ 51c8250`, run 48083301224, trust `high`; 3 compared theorems: `Erdos514.CardinalPublication.exact_cardinal_threshold`, `.small_menu_exact_liminf`, `.small_menu_and_all_powers`; Challenge `CardinalRegistryChallenge.lean` 126 lines, Mathlib-only. Review warning: `RadialEnvelopeStatement` docstring calls it a Comparator target though omitted from config. (000043's 5th compared theorem is named `Erdos514.erdos_514.variants.cardinal_threshold` — a *different* declaration in the fork's `UpstreamChallenge.lean`, statement not fetched) | **Absent** from fc entirely | `Svyable/erdos-514-palomar` head `5184655` (pushed 2026-12-09T12:33:25Z — **ahead of registered `51c8250`**); `Svyable/erdos-514` main head `a1ee9f5`: `CardinalSolution.lean` proves `exact_cardinal_threshold`, `small_menu_exact_liminf`, `small_menu_and_all_powers`, `radial_envelope`, `cardinal_bounds` (no sorry). `formalization.yaml` at `51c8250`: `sorry_count: 0`, "separate four-threshold theorem and part (ii) are not submitted" |
| `erdos_514.variants.length_bound` — part (ii) length estimate | ZFC; same `f` hypotheses | ∃ arc-length-parametrised path `γ` (`Erdos1115.IsArcLengthParam γ`, imported from fc 1115) with superpolynomial growth `∀ n`, and `∀ ε > 0, ∃ C > 0, ∀ᶠ r, lengthInDisc γ r ≤ ENNReal.ofReal (C * maxModulus f r ^ ε)` — full-disc length counting repeated visits | **RE-SUBMITTED Dec 10 00:01:09Z; mechanical verification passed** ([run 48435877059](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/48435877059)). **Still NOT registered — verified live Dec 10 17:31 CST: registry API `q=514` returns exactly 4 entries (000076, 000043, 000006, 000007), none of them the (ii) / `length_variant` entry.** First submit `57ea842a9815005163081aa8cd76053204dfb019` **FAILED** Palomar mechanical verification (run 48216040374; `Challenge.lean` did `public import Statement`, sibling module unresolvable in Palomar's standalone build: `unknown module prefix 'Statement'`). Sven re-submitted the repaired snapshot as a NEW submission (comparator.json, formalization.yaml citing the fixed snapshot's green CI); Palomar verification run **48435877059** (Palomar-side, not visible in repo Actions — status on Sven's Palomar status link). **Do NOT re-submit 57ea842 or the merge commit.** Explicitly excluded from both registered entries: 000043 abstract/feed: "Part (ii) is not among them"; 000076 yaml: "part (ii) [is] not submitted" | PR #8514 head: `sorry`, category `research solved`, **no `formal_proof` link** (unlike the other four). File's own docstring: full-disc estimate follows from Wu85 Thm B via LRW84; Chojecki [Ch26 Thm 1] bounds only length up to first circle-hit | `Svyable/erdos-514` main: root theorem `Erdos514.ShortAscent.erdos514_ii_of_sublevel` + `Erdos514.TauL15.erdos514_ii` (via `sublevelSimplyConnected_root`, no sorry in that file); `LengthSolution.lean` applies it as `length_variant`. `PathLength.lean` proves reductions `length_variant_of_weighted`, `length_variant_real_constant`, `length_variant_little_o` (δ·M(r)^ε — strictly stronger little-o form), `length_variant_of_time_power`. Standalone package `Svyable/erdos-514-ii-palomar`: main `b8b2cf0` (PR #1 merge); submit `57ea842`: 0 sorry in `Solution.lean` (`theorem length_variant : LengthStatement`), CI run 48204314906 success — **not registered**. Repair **PR #2 MERGED under tap** ("Fix Palomar canonical build: self-contained Challenge.lean", merge commit `6a15167`): Challenge.lean inlines the five Statement defs verbatim (byte-identical, diff-confirmed), sole import `public import Mathlib`; Statement.lean untouched for Solution; ci.yml gained a "Palomar gate" step replicating the standalone-Challenge compile (green on both CI runs 48430721273 + 48433554837, all 4 jobs green, axiom audit standard, 0 sorry Solution path). **New submit commit `aa6bc7e45ad0497a6bd27fb93400e7d7ce9530a7`** (differs from `ec4de27` only in review notes citing run 48430721273's green CI) — the SHA Sven re-submitted Dec 10 |

514 notes: PR #8514's body is stale — it says part (ii) "has no precise claim and is not
stated", but the head-branch file **does** state `length_bound` with a precise
`O(M(r)^ε)` bound. **Dec 10 refresh — 000076 source-commit discrepancy (UNRESOLVED):** the registry API (`api/v1/results?q=514`, rev 2430) lists 000076's source commit as `51c8250132b3d67bb4e1aa43eb2840309ff56476` (matching the matrix's 51c8250), while a `b47e50a` source commit was reported elsewhere; the origin of the `b47e50a` report was not located in this refresh, so the discrepancy stands as reported-vs-registry with the registry as the authoritative record. Naming drift: fc `length_bound` vs Svyable
`erdos514_ii_of_sublevel` / `TauL15.erdos514_ii` vs Palomar package `length_variant` —
same content modulo the little-o strengthening; not byte-compared. `CardinalChallenge.lean`
in erdos-514 main has 5 sorries (lines 12, 15, 18, 21, 24) — expected: it is the
Challenge statement file, not the proof. 000043 source:
`Svyable/formal-conjectures @ 55cbc7cb26a75048238ae11ff586861eb81ea085`, Lean v4.35.0-rc2,
run 47998089131, axioms propext/Quot.sound/Classical.choice.

## 1218 — strong limit / Komjáth

teorth: status `open`, last_update 2026-09-12; informal `open` (2026-09-12);
formal `unformalized`; **formalized `yes`, last_update 2026-12-01** — internally
inconsistent (see disagreements); forum posts 1, proof_claims 2, proof_claim_posts 1;
tags `[ramsey theory, set theory]`; prize `no`. fc 1218.lean live in fc main
(HTTP 200, md5 `8084dded6e231f3eb167d94581647d20`): 2 sorries; proved test theorems
`targets_zero`, `targets_one`, `mk_colours` (`#(ω).ToType = ℵ₀`),
`cof_omega_omega_add_one`, `aleph_omega_add_one_lt`.

| Variant | Hypothesis | Thresholds / bounds | Palomar | fc | Svyable |
|---|---|---|---|---|---|
| `erdos_1218` — main GCH/strong-limit statement | **GCH** as hypothesis (`GCH → …`); β = ω_{ω+1} | `¬ cardinalPartitionRel (ℵ_(β+1)) 3 ω (targets (ℵ_β) 4)` — `ℵ_{β+1} ↛ (ℵ_β, 4, 4, …)³` with ℵ₀ colours, triples (r=3) | **NONE** for the main statement. Entry 000069 abstract states verbatim: "The open case of Problem 1218, under GCH, is not resolved." | `sorry` (line 95; 1 of 2 sorries in file), category `research open, question` | `Svyable/erdos-1218-palomar` main head `171ac96fd5cecbedcc4ec25be72f1502fac3cd62` (merge PR #8, pushed 2026-12-09T22:14:43Z): **OPEN / unproved**. Exact gap per `research/FRONTIER-2026-12-06.md` §3: complementary hypothesis `(ℵ_β).IsStrongLimit → ¬ cardinalPartitionRel (ℵ_(β+1)) 3 ω (targets (ℵ_β) 4)` — under GCH `ℵ_β` **is** a strong limit. Missing: (1) `prefix_card_le` — **proposed, not proved** (transcript-tree bound; discharges `hdom` of `unbounded_path`); (2) `hzeros` — **explicit undischarged hypothesis** of `Erdos1218.Transcript.zero_clique_unbounded` (bounded-zero-subsequence extraction); (3) the strong-limit/GCH argument itself. README: "**Not resolved:** the corrected statement when `ℵ_β` is a strong limit, which covers every model of GCH." |
| `erdos_1218.variants.same_first_target` — Komjáth variant (first target ℵ_{β+1}) | **ZFC, no GCH** | `¬ cardinalPartitionRel (ℵ_(β+1)) 3 ω (targets (ℵ_(β+1)) 4)` — `ℵ_{β+1} ↛ (ℵ_{β+1}, 4, 4, …)³` | **PALOMAR-2026-12-05-000069** v1 (Sven), source `Svyable/erdos-1218-palomar @ 251e04670db1149ddab4e1ea00a636d0a2c72d20`, compared as `Erdos1218.erdos_1218_komjath_variant` (same statement, different name); Lean v4.35.0-rc2, verified 2026-11-29 04:45 UTC, run 46225991902, kernels Lean + nanoda + con-ron, standard axioms, Challenge.lean 88 lines / 4203 bytes | `sorry` (line 111; 2nd sorry in file) **but** carries `formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000069"` — category `research solved`. Link target verified as the 000069 entry page URL | `erdos-1218-palomar` head `171ac96`: `Solution.lean` 0 sorry, proves it via `Lex.same_first_target`. Registered at `251e046`; current head is later (`171ac96`) |
| `Erdos1218.not_cardinalPartitionRel_of_le_two_pow` — lexicographic colouring (general) | **ZFC**; `ℵ₀ ≤ μ`, `λ ≤ 2^μ`, `μ < κ₀` | `λ ↛ (κ₀, 4, 4, …)³`, i.e. `¬ cardinalPartitionRel lam 3 ω (targets κ₀ 4)` | **000069**, compared as `Erdos1218.not_cardinalPartitionRel_of_le_two_pow` | Absent from fc 1218.lean (no such theorem) | `erdos-1218-palomar` head `171ac96`: proved in `Solution.lean` via `Lex.not_rel`; 0 sorry |
| `Erdos1218.not_cardinalPartitionRel_succ_of_cof_le` — successor/cofinality case | **ZFC**; `ℵ₀ ≤ μ < κ`, `κ.ord.cof ≤ μ`, `κ ≤ 2^μ` | `κ⁺ ↛ (κ, 4, 4, …)³` | **000069**, compared as `Erdos1218.not_cardinalPartitionRel_succ_of_cof_le` | Absent from fc 1218.lean | `erdos-1218-palomar` head `171ac96`: proved via `Lex.of_not_strongLimit`; 0 sorry |
| `Erdos1218.erdos_1218_of_not_isStrongLimit` — corrected relation, non-strong-limit case | **ZFC + hypothesis `¬ (ℵ_β).IsStrongLimit`** | `ℵ_{β+1} ↛ (ℵ_β, 4, 4, …)³` whenever `ℵ_β` is not a strong limit | **000069**, compared as `Erdos1218.erdos_1218_of_not_isStrongLimit` | Absent from fc 1218.lean (fc's main `erdos_1218` is the GCH version; this conditional is not stated there) | `erdos-1218-palomar` head `171ac96`: proved via `Lex.erdos_1218_of_not_isStrongLimit`; 0 sorry. `Challenge.lean` header states explicitly: "Under GCH, `ℵ_β` is a strong limit, so this does not touch the GCH case." |

1218 notes: naming drift — fc `same_first_target` vs Svyable/Palomar
`erdos_1218_komjath_variant`; statements appear identical in form but were not
byte-compared. `Challenge.lean` at head has 4 sorries (statement placeholders,
lines 66/73/79/86); `Solution.lean` re-proves all 4 with 0 sorry. All three Palomar
entries for Sven's work list author `Sven Hardy Benson` and submission authorization
`{"relationship": "maintainer"}`; no separate submitter-name field exists in the
registry JSON. **Dec 10 refresh:** BNTP PR #14 ("Bounded-neighbourhood transversal obstruction (BNTP) for 1218", head `5e8f39d`) is **still OPEN, unmerged** — scoreboard unchanged. PR #13 ("Prove prefix_card_le: transcript tree has at most 2^ρ nodes") is also still open. The strong-limit gap (prefix_card_le / hzeros / GCH argument) remains as stated above.

## 1168 — transversal / block sizes

teorth: status `not disprovable`, last_update 2026-10-26; informal `not disprovable`;
formal `unformalized`; formalized `yes` (2026-10-23); forum posts 1; prize `no`;
tags `[set theory, ramsey theory]`. fc 1168.lean live main (87 lines): main
`erdos_1168 : ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1))` **sorry**, category
`research open`; `under_GCH (hGCH : GCH)` **sorry**, category `research solved`,
**no `formal_proof` link**; two proved test theorems
(`GCH_implies_power_aleph_omega`, `aleph_omega_succ_is_successor`) and two proved
`example`s; **no `formal_proof` annotation anywhere in the file**.

Submit package: `Svyable/erdos-1168` submit commit
`6f86db401202d87582ab41552f22e77352111e1a` ("Align Palomar metadata with all 18
verified Erdős 1168 targets", 2026-12-09T23:51:32Z), verified ancestor of main.
Main head is now `9fe64b9fb1fec3dcd7bfbc6e28f483ab92be0c2b` (#68, 2026-12-09T22:11:20Z)
— 18 commits ahead; do not order these commits by timestamp (main-head date
22:11:20Z is *earlier* than the submit commit's 23:51:32Z). Exact-commit replay run
48434413109 ("Verify Lean proof and Comparator", head 6f86db4) = **SUCCESS**.
`formalization.yaml` at 6f86db4: `sorry_count: 0`, `sorry_in_definitions: 0`,
axioms `[]`. Proof-state check at 6f86db4 (grep over all non-research `*.lean`):
**every `sorry` sits in a `*Challenge.lean` statement module** (Challenge.lean 18×
plus other `*Challenge.lean` files); zero `sorry` in `Solution.lean` or any
proof module. All 18 names occur in Solution-path files. Comparator at 6f86db4
checks exactly the 18 theorems + 15 definitions below (permitted axioms: propext,
Quot.sound, Classical.choice). **Palomar: SUBMITTED Dec 10 21:48:29Z** (repo
`Svyable/erdos-1168`, commit 6f86db4); mechanical verification run 48655491990
**PASSED** (created 2026-12-10T21:48:36Z, conclusion `success`); automated review
**still queued as of 23:02 UTC** (per the Dec 10 17:02 CST live status-page check —
the status page is JS-rendered and was not re-verified in this refresh; no failure
indicated, just a longer wait than the page's "~5 minutes"). **NOT registered yet —
verified live Dec 10 17:31 CST: registry API `q=1168` returns 0 entries (rev 2430).**
Palomar-covered stays 0. Registration is a further click by Sven on the status page
once the review clears; no action needed from him yet. **Branch contradiction RESOLVED
(verified live Dec 10 via `gh api`): the `svyable/1168-under-gch-proof` branch is
404 on `Svyable/erdos-1168` but EXISTS on `Svyable/formal-conjectures` at
`356751eed7bac7de0c3b893fc4f99ec3a1e6ee14` — the earlier matrix entry conflated the
two repos; the branch lives in the fork, not in erdos-1168.** fc upstream PRs #3792 and #1992 are
closed; #1992 is an issue, not a PR. No open fc PR links under_GCH to a Palomar entry
(the proof-link PR waits for the Palomar registration).
`formalization.yaml` at 6f86db4 cites CI run 48018382570 at 22c316d while replay
48434413109 at exactly 6f86db4 is SUCCESS; main-head yaml now cites 4388cd4 /
run 48008550981 (Palomar-prep PR #66, closed) — the submit snapshot is frozen
while main moved on. `erdosproblemaday.com/1168` says "Solution in Lean: no" —
the site tracks the open ZFC problem, not variants.

Definitions (15, all in comparator.json): `CardinalCountableColorRamsey`
(`κ → (κ, 3, 3, …)²_{ℵ₀}`, countably many colours), `Cardinal.GCH`
(`∀ o, 2^ℵ_o = ℵ_(succ o)`), `Erdos1168.StickAtAlephOmega`,
`TransversalSharpness.CountableTransversalProperty`,
`.OrderedTransversalProperty`, `FiniteLocalization.EventualCover`,
`.HasLoc`, `.HasDom`, `.up`, `.Alph`,
`TransversalSharpness.ForwardTransversalProperty`,
`.BinaryForwardTransversalProperty`, `.BackwardTransversalProperty`,
`.AsymmetricTransversalProperty`, `.PackedTransversalProperty`.

| Variant | Hypothesis | Thresholds / bounds | Palomar | fc | Svyable |
|---|---|---|---|---|---|
| `Erdos1168.erdos_1168.variants.under_GCH` | GCH: `(hGCH : GCH)` | `¬ CardinalCountableColorRamsey (ℵ_(ω+1))` — negative arrow ℵ_(ω+1) ↛ (ℵ_(ω+1), 3, 3, …)²_{ℵ₀} | NONE | `under_GCH` sorry, research solved, **no link** | @ 6f86db4, **PROVED** (via `Erdos1218.EHR.not_cardinalCountableColorRamsey_of_GCH`, universe-lift transport) |
| `Erdos1168.erdos_1168.variants.under_local_power_eq` | Local power equality only: `(hpow : (2 : Cardinal) ^ ℵ_ω = ℵ_(ω+1))` — no global GCH | Same negative arrow at ℵ_(ω+1) | NONE | **Absent from fc** | @ 6f86db4, **PROVED** (via `EHR.not_cardinalCountableColorRamsey_of_power_eq`) |
| `Erdos1168.erdos_1168.variants.under_stick` | Stick: `(hstick : StickAtAlephOmega)` — ∃ F of ℵ_ω-sized subsets of ℵ_(ω+1), #F ≤ #carrier, every full-size X ⊇ some S∈F | Same negative arrow; Garti–Hayut–Shelah Thm 3.3 specialized to ℵ_ω | NONE | **Absent from fc** | @ 6f86db4, **PROVED** (via `Erdos1168.Stick.negative_of_stick`) |
| `Erdos1168.TransversalSharpness.countable_transversal_iff` | ZFC only; infinite μ: `(hμ : ℵ₀ ≤ μ)`; countably indexed disjoint blocks, backward zero-neighbourhoods ≤ μ | `CountableTransversalProperty μ κ ↔ Order.succ μ < κ` — **least sufficient uniform lower block size is μ⁺⁺** | NONE | **Absent from fc** (local ZFC result) | @ 6f86db4, **PROVED** |
| `Erdos1168.TransversalSharpness.ordered_transversal_one_sided_iff` | ZFC; `(hμ : ℵ₀ ≤ μ)`; well-ordered blocks, #I ≤ μ, backward-only bounds | `OrderedTransversalProperty μ κ false ↔ Order.succ μ < κ` (threshold μ⁺⁺) | NONE | Absent from fc | @ 6f86db4, **PROVED** |
| `Erdos1168.TransversalSharpness.ordered_transversal_two_sided_iff` | ZFC; `(hμ : ℵ₀ ≤ μ)`; two-sided bounds | `OrderedTransversalProperty μ κ true ↔ μ < κ` (threshold drops one successor: μ⁺) | NONE | Absent from fc | @ 6f86db4, **PROVED** |
| `Erdos1168.FiniteLocalization.finite_successor_iff` | ZFC; `(hμ : ∀ n, ℵ₀ ≤ μ n)`, `(hκ : ℵ₀ ≤ κ)`, `d : ℕ` | `HasLoc (Alph μ d) μ κ ↔ ∀ j < d, HasDom (Alph μ (j+1)) κ` — finite-successor slalom localization ≡ domination tests; d=0 is full-width slalom | NONE | Absent from fc | @ 6f86db4, **PROVED** |
| `Erdos1168.TransversalSharpness.forward_transversal_iff` | ZFC; `(hμ : ℵ₀ ≤ μ)`, `(hθ : ℵ₀ ≤ θ)`, `twoSided : Bool` | `ForwardTransversalProperty μ θ κ twoSided ↔ μ < κ ∧ θ ≤ κ` — exact threshold `max μ⁺ θ`, with or without extra backward bounds | NONE | Absent from fc | @ 6f86db4, **PROVED** |
| `Erdos1168.TransversalSharpness.forward_binary_iff` | ZFC; no cardinality hypotheses | `ForwardTransversalProperty μ θ κ twoSided ↔ BinaryForwardTransversalProperty μ θ κ twoSided` — every local positive-transversal question reduces to two colours | NONE | Absent from fc | @ 6f86db4, **PROVED** |
| `Erdos1168.TransversalSharpness.backward_transversal_parallel` | ZFC; `(hρ : ℵ₀ ≤ ρ)`, `(hμρ : μ < ρ)`, `#I ≤ ρ`, `∀ i, #(Iio i) < ρ`, block size `Order.succ ρ ≤ #(W i)` | Sufficient condition (not iff): strict predecessor bounds suffice even with ρ blocks; block-size floor ρ⁺ | NONE | Absent from fc | @ 6f86db4, **PROVED** |
| `Erdos1168.TransversalSharpness.backward_transversal_sharper_upper` | ZFC; `(hμ : ℵ₀ ≤ μ)`, `(hκ : Order.succ (max (Order.succ μ) θ) ≤ κ)` | Sufficient condition: backward-only bounds suffice at `(max μ⁺ θ)⁺` for initial-ordinal families of size θ | NONE | Absent from fc | @ 6f86db4, **PROVED** |
| `Erdos1168.TransversalSharpness.backward_transversal_iff` | ZFC; `(hμ : 1 ≤ μ)`, `(hθ : ℵ₀ ≤ θ)` | `BackwardTransversalProperty μ θ κ ↔ Order.succ (Order.succ μ) ≤ κ ∧ Order.succ θ ≤ κ` — exact threshold μ⁺⁺ and θ⁺; no GCH/regularity | NONE | Absent from fc | @ 6f86db4, **PROVED** |
| `Erdos1168.TransversalSharpness.forward_transversal_positive_iff` | ZFC; `(hμ : 1 ≤ μ)`, `(hθ : ℵ₀ ≤ θ)`, `twoSided : Bool` | `ForwardTransversalProperty μ θ κ twoSided ↔ μ < κ ∧ θ ≤ κ` (positive degree bound) | NONE | Absent from fc | @ 6f86db4, **PROVED** |
| `Erdos1168.TransversalSharpness.asymmetric_transversal_iff` | ZFC; `(hμ : 1 ≤ μ)`, `(hν : 1 ≤ ν)`, `(hθ : ℵ₀ ≤ θ)` | `AsymmetricTransversalProperty μ ν θ κ ↔ (μ⁺⁺ ≤ κ ∧ θ⁺ ≤ κ) ∨ (ν < κ ∧ θ ≤ κ)` — either directional guarantee suffices, minimum optimal | NONE | Absent from fc | @ 6f86db4, **PROVED** |
| `Erdos1168.TransversalSharpness.exists_disjoint_cardinal_refinement` | ZFC; `(hκ : ℵ₀ ≤ κ)`, `#I ≤ κ`, every `#(W i) ≥ κ` | ∃ pairwise-disjoint `U i ⊆ W i` with `#(U i) = κ` exactly — incl. singular κ | NONE | Absent from fc | @ 6f86db4, **PROVED** |
| `Erdos1168.TransversalSharpness.packed_transversal_iff` | ZFC; `(hμ : 1 ≤ μ)`, `(hν : 1 ≤ ν)`, `(hθ : ℵ₀ ≤ θ)`, `(hκ : ℵ₀ ≤ κ)` | `PackedTransversalProperty μ ν θ κ ↔ (μ⁺⁺ ≤ κ ∧ θ⁺ ≤ κ) ∨ (ν < κ ∧ θ ≤ κ)` — dropping disjointness + requiring a full packing of κ transversals does NOT raise the threshold | NONE | Absent from fc | @ 6f86db4, **PROVED** |
| `Erdos1168.TransversalSharpness.positive_transversal_extend` | ZFC; `(hκ : ℵ₀ ≤ κ)`, `μ < κ`, `ν < κ`, `∀ i, #(Iio i) < κ`, partial transversal on `S` with `#S < κ`, compatible | Any compatible partial positive transversal extends to a full one (preserving `p` on `S`) | NONE | Absent from fc | @ 6f86db4, **PROVED** |
| `Erdos1168.TransversalSharpness.positive_transversal_factorization` | ZFC; `(hκ : ℵ₀ ≤ κ)`, `μ < κ`, `ν < κ`, `θ ≤ κ`, equal-sized disjoint blocks `#(W i) = κ` | ∃ strong colouring `f : κ.ord.ToType → ∀ i, W i`, bijective in each block, positive transversal — works for singular κ | NONE | Absent from fc | @ 6f86db4, **PROVED** |
| `Erdos1168.erdos_1168` (main, open ZFC problem) | ZFC, no hypotheses | `¬ CardinalCountableColorRamsey (ℵ_(ω+1))` unconditionally — still OPEN | NONE | **sorry**, research open, no link | NOT proved; explicitly out of scope in formalization.yaml |

1168 notes: `formalization.yaml` at 6f86db4 describes the package as the solved GCH
variant, the classical local power equality variant, and the stick-based conditional
result of Garti, Hayut and Shelah (Thm 3.3, specialized to ℵ_ω), plus the exact local
ZFC threshold for countable backward-zero transversals. Sources: Erdős–Hajnal–Rado
1965 (DOI 10.1007/BF01886396); Garti–Hayut–Shelah arXiv:2502.16625 (author
endorsement: not-contacted); related formalization by Ian Qvist (Genbox) via
lefttosolve2/open-math-agents PR #3357 (head cd327916891d07f63014969bb94386fb16dfb99b)
— "a complete source-level provenance comparison remains pending" (UNVERIFIED).
Review status self-assessed, no human review.

## 30 — Erdős–Turán / Sidon

teorth: status `open`, last_update 2025-08-31; informal `open`; formal
`unformalized`; formalized `yes` (2025-08-31); prize **"$1000"**; forum posts 9,
proof_claims 2; OEIS [A143824, A227590, A003022]. **Stale** — formal_status
"unformalized" despite two Palomar registrations (Nov 29 / Dec 3, 2026) linked
from fc. fc 30.lean live: proved textbook lemmas `elementary_difference_count`,
`distinct_sums_card`, `distinct_sums_in_range`, `erdos_turan_counting`,
`lindstrom_weak` (|A| ≤ ⌊√(2N)⌋+1). `h N := Finset.maxSidonSubsetCard (Finset.Icc 1 N)`.

| Variant | Hypothesis | N^{1/4} coefficient / bound | Palomar | fc | Svyable |
|---|---|---|---|---|---|
| `Erdos30.erdos_30` (main open problem) | none | ∀ᵉ ε>0, `h(N) − √N =O[N^ε]` — OPEN | — (open problem) | **sorry**, research open | Not proved |
| `Erdos30.erdos_30.variants.O_one` | none | `h(N) − √N =O[1]` — stronger conjecture, OPEN | — | **sorry**, research open | Not proved |
| `Erdos30.erdos_30.variants.erdos_turan` | none (asymptotic, ∀ᶠ N) | `∃ C, ∀ᶠ N, h(N) ≤ √N + C·N^{1/4}` — coefficient is an **existential C, not a numeral**; Svyable proves it with **C = 2** (via Lindström, `1 ≤ N^{1/4}` for N ≥ 1) | **NONE for this variant** (not submitted) | **sorry**, research solved, **no formal_proof link** | Svyable/erdos-30 main `380b1aa59ef124b9b900ca8b48380de79fa6e420`, **PROVED, unsubmitted** (held for CHO/Hou–Zhao bundle). `Solution.lean` proves `erdos_turan` with C=2; `Erdos30.lean` proves `lindstrom` + `sidon_card_le_lindstrom` sorry-free; only sorries in repo are Challenge.lean:99,112 (statement placeholders). CI "Verify Lean proof" SUCCESS at 380b1aa. `comparator.json` checks only `Erdos30.erdos_turan`. `formalization.yaml` marked DRAFT |
| `Erdos30.erdos_30.variants.lindstrom` | all N (no ∀ᶠ) | coeff **1**: `h(N) ≤ √N + N^{1/4} + 1` for all N | **PALOMAR-2026-11-29-000061** v1, **aimer-qz** — 5-problem bundle "Erdos Combinatorial Number Theory Formalizations (#1, #30, #329, #350, #470)", source aimer-qz/erdos-406-lean4-certified @ `b3f9d6461e07c49ba54d0f34daf7b46116135dfc`, checked theorem `PalomarErdos.erdos_30_lindstrom`; archived 2026-11-29T10:15:37Z; trust high | **sorry** in fc, `formal_proof` → 000061 v1 | Proved as `Erdos30.lindstrom` in Svyable/erdos-30 (main 380b1aa) — NOT re-registered (`formalization.yaml`: do not duplicate the Lindström registration) |
| `Erdos30.erdos_30.variants.balogh_furedi_roy` | ∀ᶠ N (sufficiently large) | coeff **0.998**: `h(N) ≤ √N + 0.998·N^{1/4}` | **PALOMAR-2026-12-03-000049** v1, **nyapicom** — "Upper bounds for Sidon sets: Balogh–Füredi–Roy and O'Bryant (Erdős Problem 30)", source nyapicom/erdos30-sidon-bounds @ `6b66ea7f3c0855630aef6782dd02c605433600ea`, checked theorem `Erdos30Sidon.balogh_furedi_roy`; archived 2026-12-03T11:36:04Z; trust high | **sorry** in fc, `formal_proof` → 000049 v1 | Not proved in Svyable/erdos-30 |
| `Erdos30.erdos_30.variants.obryant` | ∀ᶠ N | coeff **0.99703**: `h(N) ≤ √N + 0.99703·N^{1/4}` | **PALOMAR-2026-12-03-000049** v1, **nyapicom** (same entry), checked theorem `Erdos30Sidon.obryant` | **sorry** in fc, `formal_proof` → 000049 v1 | Not proved in Svyable/erdos-30 |
| `Erdos30.erdos_30.variants.carter_hunter_obryant` (CHO) | ∀ᶠ N | coeff **0.98183**: `∃ C, ∀ᶠ N, h(N) ≤ √N + 0.98183·N^{1/4} + C` (current record in fc) | NONE | **sorry**, research solved, **no formal_proof link** | Svyable/erdos-30: scope only — open PR #2 "Scope: CHO record bound (0.98183)" (head `6ac5bd69`, file `research/CHO-SCOPE.md` only; CI green at head). Not proved. Hand-verifiable §2 route gives 0.99529 (b ≤ 1.99058, coeff b/2); full 0.98183 needs a verified-LP pipeline (40,964 floating-point LPs, no exact certificates published) |
| `Erdos30.erdos_30.variants.singer` (lower bound) | ∀ ε>0, ∀ᶠ N | `(1−ε)·√N ≤ h(N)` — lower bound, no N^{1/4} coefficient | NONE | **sorry**, research solved, no link | Not formalized (`formalization.yaml`: second burner target, pending perfect difference sets). **Dec 10 refresh: free-variant farm batch-1 verdict BLOCKED** — exact blocker per the erdos-30 README: **no perfect difference set API in Mathlib**; the construction (projective planes over `𝔽_q`, `q` prime power) would have to be built from scratch |
| `Erdos30.erdos_30.variants.isEquivalent_sqrt` | none | `h(N) ~ √N` | NONE | **sorry** despite "research solved" category | Not proved. **Dec 10 refresh: free-variant farm batch-1 verdict BLOCKED** (per the Dec 10 brief). Exact blocker NOT discoverable from the local `~/workspace/erdos-cook/erdos-30` clone: the farm branch `research/farm-30-isEquivalent-sqrt` exists there but carries no additional commits beyond the Hou–Zhao head `7a6e76d`, and no farm verdict file was found in the clone — the blocker is unrecorded, not absent |
| Hou–Zhao (**NON-fc variant**) | ∀ᶠ N (asymptotic + O(1)) | coeff **0.94349… < 0.9435**: `F(N) ≤ N^{1/2} + γ₀N^{1/4} + O(1)`, γ₀ = 0.94349…; arXiv:2607.01169 "An Improved Upper Bound for Finite Sidon Sets via Vector-Valued Smoothing", submitted 1 Jul 2026 (v1), last revised 4 Sep 2026 (v3); **no "Journal ref" on the arXiv abstract page — unrefereed as far as the page shows**; 8-kernel vector-smoothing, exact rational certificate of **129 covering inequalities**, √(ab) = 0.943492590713545… (verified from repo HbZhao1/sidon-vector-smoothing README, pushed 2026-07-04) | NONE | **Absent from fc** | Svyable/erdos-30: attack running, NOT in Lean — open PR #4 "Hou-Zhao optimize" (head `394169b`, CI green) with exact-rational certs down to γ = **0.942837379248193** (m=128, L=6, R=8, 769 inequalities, `certs/cert_m128_L6_R8.json`); open PR #3 "Hybrid: Hou–Zhao × CHO/ETSSE — verdict no gain" (head `a1ee85c`). **Second-best, not the record:** the Tao optimization catalog lists **0.942809048611** [Nutz26] (n=4096, m=8192, L=12, D=10^18, 98,305 covering inequalities, exact 256-bit integer arithmetic, cert `sidon_c5a_n4096_cert.json` SHA-256 `5bf70f6f…38aa2`, gap 7.03e-9 above the 2√2/3 = 0.9428090415 smoothing barrier; independent cert [Var26] gives 0.9428095) in the same symmetric framework. Finer-grid optimization is DEAD (gains ~1/m² toward an already-reached floor); next attack must change the framework. PR #4's γ = 0.942837379248193 re-verified exact by integer-checker re-run Dec 10; correction comment posted on erdos-30 PR #4 (Dec 10) |

30 notes: 000061's abstract also covers Erdős #1, #329, #350, #470 — a bundle,
not a #30-only entry. 000049's abstract states the Erdős–Turán window inequality
and Lindström's bound were proved "on the way" as intermediate lemmas — they are
NOT among its two checked theorems. fc category ≠ proved: `singer` and
`isEquivalent_sqrt` are labelled "research solved" yet still `sorry`; only
`lindstrom`, `balogh_furedi_roy`, `obryant` carry `formal_proof` links. Tracked Palomar entry (not an fc variant): **PALOMAR-2026-12-05-000029 (Umaru)** — Lean-verified 2√2/3 upper bound (symmetric-framework floor); exact statement not yet verified firsthand, row pending.

### Lead 30 attack — three-defect identity

The lead 30 attack is the three-defect identity (Svyable/unsolved-math-lab @ `b87f092`, `research/sidon-three-defect/` — README + `SidonDefect.lean` + `ledger.py`). Exact identity: `M[1+a(k−1)/H]−k² = 2MD+MV+B(2k+B)`; asymptotic: `c_N = √(ab) − [N^{1/4}D + (N^{1/4}/2)V + N^{−1/4}B] + o(1)`, where D = missing short differences, V = uneven smoothed occupancy, B = endpoint overshoot. A uniform lower bound η > γ−2√2/3 on the bracket for near-extremal Sidon sets would beat 2√2/3 without kernel tuning. Evidence: 926 exact checks (`ledger.py`); `SidonDefect.lean` verifies the scalar step (Lean 4.33.1, `propext` + `Quot.sound`). Missing step: the uniform slack bound for actual Sidon sets. No record claim until it is proved.

2√2/3 distinction, recorded exactly: 2√2/3 is an upper bound on the Sidon constant, not a lower bound on what methods can achieve — the symmetric framework's optimality is a separate claim from the constant's value.

## 460 — divergence

teorth: prize `no`; informal `open`, last_update 2025-08-31; formal
`unformalized`; status `open`, last_update 2025-08-31; formalized `no`,
last_update 2025-08-31; forum posts 22; comments `"ambiguous statement"`; tags
`[number theory]`. fc 460.lean: **ABSENT — verified live HTTP 404**. There is no fc
name for any 460 variant; all variant names below are the Svyable repo's own.
Palomar: **NONE** (not found — caveat: no full-registry endpoint; checked
`recent.json` 200 most recent + `feed.xml` + site search + both repos' statements;
`data.palomar-registry.org/recent.json` raw `460` hits are false positives inside
other abstracts).

Svyable/erdos-460 main head `0cb60bb6acc0a2e7bc7d6986a794d24d7d9cb1ae` ("Retain
acquisition-time support and force local exceptional-capacity saturation (#30)").
`Challenge.lean` declares 5 theorems, all `sorry`; `Solution.lean` proves all 5
with **0 sorry tokens**. CI at head `0cb60bb` (2026-12-09 22:08:14Z): "Analytic
comparator audit" **success**, "Mathlib-only oscillation candidate" **success**,
"Tau Ceti 4.36 Selberg interface" **success**, "Independent proper progression
replay" **success**. `comparator.json` lists the 5 theorems
(`Erdos460.greedy_exists`, `rough_forced`, `proper_mean`,
`greedy_proper_bounded_subsequence`, `greedy_proper_not_tendsto`) + 6 definitions,
permitted axioms `propext`, `Classical.choice`, `Quot.sound`. Analytic input is
Eric Li's average-order theorem (arXiv:2606.17955), pinned Lean port at
`2fb556fbe1d9ed4ff30eaf6cf4924d641a63cbc7`. Both greedy conventions are selected
by a `Bool` (`includeZero` / `shift b`, shift 0 or 2).

| Variant | Hypothesis | Thresholds / bounds | Palomar | fc | Svyable |
|---|---|---|---|---|---|
| proper-only mean bound — `Erdos460.proper_mean` | Admissible families `A n` with `roughSet n ⊆ A n`, both conventions | `∃ C ≥ 0, ∃ N₀, ∀ N ≥ N₀, ∑_{n∈[1,N]} properWeight n (A n) ≤ C * N`. Proof: prefix sums of Li's `M` and `L` are both `e^{-γ} N log log N + O(N)`; difference is `O(N)`. `C` is existential, **not numerically pinned** | NONE | Absent (404) | @ `0cb60bb` — **proved** (Solution.lean, 0 sorry; Analytic comparator audit success at head) |
| proper-only bounded subsequence — `Erdos460.greedy_proper_bounded_subsequence` | Greedy families `∀ n, Greedy b n (A n)`, either `b : Bool` | `∃ C ≥ 0, ∀ b A, ∀ K, ∃ n ≥ K, properWeight n (A n) ≤ C`; proof uses `C := 2*C+1` from `proper_mean` via a dyadic block `(m, 2m]` | NONE | Absent | @ `0cb60bb` — **proved** (0 sorry; same audit) |
| proper-only non-divergence — `Erdos460.greedy_proper_not_tendsto` | Greedy families, either convention | `¬ Tendsto (fun n ↦ properWeight n (A n)) atTop atTop` — the proper-only sum does **not** tend to +∞ | NONE | Absent | @ `0cb60bb` — **proved** (0 sorry; same audit) |
| greedy existence + forced rough — `Erdos460.greedy_exists`, `Erdos460.rough_forced` | Every `n`, both conventions | Finite greedy set exists for every `n`; `roughSet n ⊆ A` for every greedy `A` (rough = no prime divisor `≤ n−m`; `1` always rough) | NONE | Absent | @ `0cb60bb` — **proved** (0 sorry; same audit) |
| Proper-only oscillation (Mathlib-only) — `Erdos460.greedy_proper_unbounded_above`, `Erdos460.greedy_proper_large_on_progression` (`Oscillation.lean`) | Greedy families, both conventions | `∀ C, ∀ K, ∃ n ≥ K, ∀ greedy A, C < properWeight n A` (limsup = ∞ along factorial inputs `n = Q + shift b`, `Q = (z+3)!`); same threshold exceeded on an **entire eventual arithmetic progression** (`∃ M > 0, ∀ Q, M ∣ Q → M ≤ Q → …`). Via divergence of `∑ 1/p` over odd primes. Consistent with non-divergence: oscillation, not divergence | NONE | Absent | @ `0cb60bb` — **proved** (`Oscillation.lean`, 0 sorry; "Mathlib-only oscillation candidate" success at head). `ProgressionChallenge.lean` carries 4 sorries by design (statement module) |
| **Full pointwise divergence** (full truncated sum, rough + proper, `→ ∞` for every `n`) | Greedy families, both conventions | No bound — the original problem | NONE | Absent | **OPEN — no Lean theorem states it.** `research/TauCetiSievePilot.md`: "The main open pointwise question is to show divergence of the full truncated greedy sum in both conventions (or find a counterexample)." |
| Density-one divergence (rough + full sums) | Greedy families, both conventions | `∀ fixed T, lim (1/N)·#{n ≤ N : R(n) ≤ T} = 0`; `R_D ~ e^{-γ} log log D` a.s. in profinite model | NONE | Absent | **WRITTEN ONLY, not Lean-proved.** `research/RoughDensityDivergence.md` (2026-12-06): "Written proof candidate, not Lean-checked or independently refereed… does not rule out a sparse infinite exceptional sequence." Same for `research/RoughCenteredFluctuations.md` |
| Split concentration (★) `E\|P·C − E[P]E[C]\| ≤ η_D·E[P]E[C]`, `η_D → 0` (dyadic block `[D,2D)`, `P` prime-block sum, `C` composite-block sum) | Profinite model | **REFUTED: `η_D ≥ 1/2` for every `D`** (in fact `η_D ≥ 1/2 − o(1)`); `P = 0` identically when `X` odd (Haar measure 1/2), since odd `p` gives even translate `n−p`, killed by prime 2 | NONE | Absent | **Refutation argument written-only; only the arithmetic core is Lean-checked.** `research/SplitConcentration.lean`, 0 sorry: `parity_kill` (`2 ∣ (n−p)` for odd `n,p`), `parity_kill_ge`, `mean_zero_identity` (`(q−1)+(q−2)(q−1)=(q−1)(q−1)`). Note itself: "No Lean certification except for the two small lemmas…, no independent referee review." |
| Mixed term sign — `M_D` | Dyadic block, profinite model | Even half is **exactly** `−m_D^P · m_D^{C,even}`; odd–odd correlation `ρ ≥ 1.32` exact; **sign of `M_D` OPEN** — "Determining the sign of `M_D` is equivalent to beating the divisor-expansion bound on the odd side by a constant factor" (`research/SplitConcentration.md` §6) | NONE | Absent | **OPEN.** Lean-checked fragments only: `research/MixedPrimeComposite.lean` (`mixed_parity_even_witness`, `mixed_parity_not_both_rough`, 0 sorry) proves the even-half identity's parity core; `research/MixedCovarianceBound.lean` proves only the elementary `quadratic_block_bound` (`x² ≤ u² + v·x → x ≤ u+v`), 0 sorry |
| Zero-liminf / limiting law / no-atom-at-zero / exact-zero | Greedy families | Zero-liminf candidate: `liminf P(n) = 0` with quantitative bound `O((1 + log log y)/log y)` and positive lower density of small values | NONE | Absent | **WRITTEN ONLY** (`research/ZeroLiminf.md`, `ProperLimitingLaw.md`, `NoAtomAtZero.md`, `ExactZero.md`): "Two finite suppression lemmas have Lean candidates; full analytic formalization and independent review pending." |

460 notes: `formalization.yaml` cites verification "at main `7d3812b` (merge of PR
#15, 2026-12-08)" — stale run numbers, but the Analytic comparator audit succeeded
at head `0cb60bb`, so the 5-theorem package is CI-green at head. No `lake build`
was run by the researcher; proof states rest on 0-sorry greps + CI conclusions.

## 517 — Fabry gaps / Fejér

teorth: prize `no`; informal `open`, last_update 2025-08-31; formal
`unformalized`; status `open`, last_update 2025-08-31; formalized `yes`,
last_update 2025-12-29; forum posts 1; tags `[analysis]`. (Internal inconsistency:
`formal_status: unformalized` vs `formalized: yes` in the same entry.) Palomar:
**NONE** (not found; same no-full-registry caveat as 460). **Palomar submission
pending Sven's click:** the Fejér package (branch `palomar/fejer-submission`,
commit `223ae00f13759a7521d37fb36b56e4dc6b620a1a`) is ready; the submission form was
prepared Dec 10 16:25 CST, its 15-minute window expired ~16:40 CST, and **click
status is unknown as of this refresh** — re-prep needed if he did not click. fc 517.lean live:
HTTP 200, 1,883 bytes, 51 lines. `HasFabryGaps n := StrictMono n ∧ Tendsto
(fun k => n k / (k:ℝ)) atTop atTop`; `HasFejerGaps n := StrictMono n ∧
Summable (fun k => (n k : ℝ)⁻¹)`; plus a **proved** (non-sorry)
`HasFejerGaps.hasFabryGaps`.

Svyable/erdos-517 main head is now **`8276a8b8d070e7a452ec722f6c8d2487f2d46720`**
("Merge pull request #26", 2026-12-10T22:04:55Z). **PR #26 MERGED Dec 10 22:04 UTC
("§3 assembly: Biernacki's Fejér variant, unconditional") — `fejer` is now PROVED,
unconditionally, with no growth/order hypothesis.** `Challenge.lean`: 2 theorems, both `sorry`. `Solution.lean` →
`Erdos517.LowerOrder` → `Erdos517.Main`; **all files under `Erdos517/` have 0
sorry tokens**. `comparator.json` lists 3 theorems (`finite_order`,
`finite_lower_order`, `fejer_of_finite_order`), definitions `HasFabryGaps`,
`HasFejerGaps`, axioms `propext`, `Quot.sound`, `Classical.choice`.
`formalization.yaml` claims `sorry_count: 0`, same axioms. CI at head `5493e79`:
"Verify Lean proof" **success**; "Finite-order theorem replay" **failure**
(run 48416863692, 2026-12-09 22:08:14Z) — see below. **The replay failure is now
fixed at the submission snapshot (below), not at main head `5493e79`.**

| Variant | Hypothesis | Thresholds / bounds | Palomar | fc | Svyable |
|---|---|---|---|---|---|
| `erdos_517` (main, Fabry gaps) | `HasFabryGaps n` (`nₖ/k → ∞`), `∀ k, a k ≠ 0`, `∀ z, HasSum (fun k => a k * z ^ n k) (f z)` | Conclusion `{x : ℂ \| f x = z}.Infinite` for every `z : ℂ`. **No order hypothesis** | NONE | **`sorry`**; `@[category research open, question, AMS 30]`; no `formal_proof` link | **OPEN, not attempted.** Not in Svyable `Challenge.lean`. NOTES.md: "Open: Erdős 517 itself (no order hypothesis)." |
| `erdos_517.variants.fejer` (fc; Biernacki 1928) | `HasFejerGaps n` (`∑ 1/nₖ < ∞`, i.e. `Summable (fun k => (n k : ℝ)⁻¹)`), `∀ k, a k ≠ 0`, same `HasSum` | Same conclusion `{x \| f x = z}.Infinite`. **No growth/order hypothesis** | NONE — **submission pending Sven's click** (package branch `palomar/fejer-submission` @ `223ae00f`; form prepared Dec 10 16:25 CST, window expired ~16:40, click status unknown) | **`sorry` despite `@[category research solved, AMS 30]`; no `formal_proof` link** (grep of the live file found none) | **PROVED Dec 10.** Main head `8276a8b` (PR #26 merged 22:04:55Z). Submission package `palomar/fejer-submission` @ `223ae00f13759a7521d37fb36b56e4dc6b620a1a`: `Challenge.lean` declares exactly the fc `fejer` statement verbatim plus `infinite_preimage_of_fejer_gaps` and `fejer_g_constant`; `comparator.json` lists those 3 theorems (`Erdos517.infinite_preimage_of_fejer_gaps`, `Erdos517.erdos_517.variants.fejer`, `Erdos517.fejer_g_constant`), definitions `HasFabryGaps`/`HasFejerGaps`, permitted axioms propext/Quot.sound/Classical.choice, `enable_nanoda: true`. **Exact-commit replay run 48660079655 ("Finite-order theorem replay", head 223ae00f) = SUCCESS** (created 2026-12-10T22:13:39Z); **"Verify Lean proof" run 48660090782 at the same head = SUCCESS**. Svyable-proved for 517: **3 → 4**. |
| `erdos_517.variants.finite_order` (Pólya 1929) | fc `erdos_517` hypotheses **plus** `hord : ∃ (ρ : ℕ) (C : ℝ), ∀ z, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ ρ)` | Same conclusion. **This is the ONLY difference from fc's `erdos_517`: the added finite-order hypothesis.** Proof goes via `Polya.infinite_preimage`, which needs only `StrictMono n` + unbounded gaps `n_{k+1} − n_k` | NONE | **Not in fc** (no such variant in live 517.lean) | @ `5493e79` — **proved** in `Erdos517/Main.lean` (0 sorry in `Erdos517/`); "Verify Lean proof" success at head. **BUT independent Comparator replay FAILS at head** (see below) |
| `erdos_517.variants.finite_lower_order` (Sons 1970, Cor. 5) | fc hypotheses plus `hlower : ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : ℝ, ∃ r : ℝ, 1 ≤ r ∧ R ≤ r ∧ ∀ w : ℂ, ‖w‖ = r → ‖f w‖ ≤ Real.exp (r ^ ρ)` (bound only on a cofinal sequence of circles) | Same conclusion | NONE | **Not in fc — only proposed.** fc PR #9698 ("Erdős #517: add the finite-lower-order case", head `a01cccce634beb01cc97bd8c0382644b04e53f8b`) is **OPEN, `merged_at: null`**; issue #9697 also open | @ `5493e79` — **proved** in `Erdos517/LowerOrder.lean` (0 sorry). Same replay-failure caveat as `finite_order` (it is one of the 3 compared theorems) |
| `erdos_517.variants.fejer_of_finite_order` (reduction, Svyable-only name) | `HasFejerGaps n` **plus** the same finite-order `hord` as above | Same conclusion. Reduction: `gaps_unbounded_of_hasFejerGaps` (`Erdos517/Fejer.lean`, 0 sorry — Fejér gaps force unbounded differences) + `infinite_preimage`. **Does NOT prove fc's `fejer` variant** (which has no growth hypothesis) | NONE | Not in fc | @ `5493e79` — **proved** in `Erdos517/Main.lean` (0 sorry). **But it is NOT declared in `Challenge.lean`** (which declares only `finite_order` + `finite_lower_order`) even though `comparator.json` lists it — this mismatch is what breaks the replay (below). **Superseded for the `fejer` target by PR #26 / the 223ae00f package, which proves the unconditional fc statement.** |

517 notes: **replay was red at head `5493e79`, now green at `223ae00f`.** `gh run view
48416863692 --log-failed` (Svyable/erdos-517, head `5493e79`): `lake build`
succeeds, then LeanExport PANICs — `Constant
Erdos517.erdos_517.variants.fejer_of_finite_order not found in environment` —
because the replay exports from `Challenge`, where that theorem is not declared
(it lives in `Main.lean`). Same failure at `53c9d79` (Dec 8). So the three
theorems are proved in source (0 sorry, `lake build` green) but the **independent
Comparator replay was failing at head due to a packaging/config mismatch**,
not a proof failure. The repo's own NOTES.md anticipates this class of issue
("A configured job is not a passing receipt"). The **new** submission snapshot
`223ae00f` does not repeat the mistake: its `Challenge.lean` declares exactly the
three compared theorems, and replay run 48660079655 + "Verify Lean proof" run
48660090782 both succeed at that head. **PR #19** ("M3: weak Mahler derivative bound
+ literature check / sharp-form obstruction", the redundant weak derivative bound)
is **still OPEN and untouched — Sven's decision**, per the Dec 10 brief. fc PRs #3202 and #2680 (both
closed) are titled "formally solved erdos_517 fejer in 517" — yet the live file
still has `sorry` (contents not inspected). Contents of #16 auxiliary modules
(`CenterRigidity`, `SpectralGap`, `SparseTruncation`, `SynchronizedGaps`,
`GapRecurrence`) were not audited beyond the 0-sorry grep; they are not in
`comparator.json`. `fejer_of_finite_order` vs fc `fejer`: same base name pattern,
different theorems — the Svyable one adds the finite-order hypothesis that fc's
does not have. Do not conflate them.

## 881 — additive bases, k-cases

teorth: informal `open` (2025-08-31); formal `Lean` (2026-12-04, url → 000121);
status `open (Lean)` (2026-12-04); formalized `yes` (2025-12-10); forum posts 3.
fc 881.lean live: `erdos_881` (main question, all k) `research solved`,
**linked → 000121**, body still `sorry` in fc (proof lives in the Palomar repo).
Palomar API search `q=881` returns exactly two 881 entries (plus unrelated 141).

| Variant | Hypothesis | Thresholds / bounds | Palomar | fc | Svyable |
|---|---|---|---|---|---|
| `Erdos881.erdos_881` (main question, all k) | Minimal asymptotic basis of order k (exact-sum, repetition allowed); asks whether some infinite B ⊆ A leaves a basis of order k+1 | Negated by k=17 counterexample: A ∋ 0, minimal order 17, A∖B never a basis of order 18 | **PALOMAR-2026-12-03-000121, Max Guillabert** (not ours). Repo `max-otc/crx-erdos-881` @ `41353a7b3b1e9faf39b1360da42099d8e0fd251d`, registered 2026-12-03T22:55:17Z; theorems `Erdos881.erdos_881_disproof`, `Erdos881.erdos_881_counterexample`; toolchain v4.35.0-rc2; axioms propext/Quot.sound/Classical.choice; arXiv:2612.07791 | `research solved`, **linked → 000121**, body `sorry` in fc | Not proved here. See k=12 row below |
| `Erdos881.erdos_881.variants.two` (k=2, positive, with minimality) | A minimal asymptotic basis of order 2 | ∃ infinite B ⊆ A with A∖B a basis of order 3 | **PALOMAR-2026-11-09-000017, Bruce Lee** (not ours). Repo `BruceLoveLee000/erdos-lean-proofs`, project `palomar/erdos881-k2` @ `caacb396739c327a3444ab69ce56a68b4d8887fd`, registered 2026-11-09T17:10:47Z; theorems `Erdos881K2.infinite_deletion_of_two_basis`, `Erdos881K2.erdos_881_two`, `Erdos881K2.not_minimal_three_of_two_basis`; toolchain v4.35.0 | `research solved`, **linked → 000017**, body `sorry` in fc | Not addressed by Svyable repo |
| `Erdos881.erdos_881.variants.two_of_basis` (k=2, positive, **without** minimality) | Any asymptotic basis of order 2 (minimal or not) | ∃ infinite B ⊆ A with A∖B a basis of order 3 (strictly stronger; implies `variants.two`) | **Same 000017, Bruce Lee** — both k=2 fc variants link to this one entry | `research solved`, **linked → 000017**, body `sorry` in fc | Not addressed by Svyable repo |
| k=12 counterexample (Svyable-only; **no fc name exists**) — `Erdos881K12.erdos_881_counterexample_12` in `Challenge.lean` | Residue-trap construction re-run at w=11 (13-fold sums, 12 labels, Λ=2⁶⁴, L=64, a=6); needs tight Old bound | ∃ A, 0∈A, minimal order 12, ∀ infinite B ⊆ A, A∖B not a basis of order 13. k=11 provably out of reach of this method (`w10_impossible`); authors' stated boundary is k≥13 | NONE (not submitted) | Absent from fc | **`Svyable/erdos-881-k12` @ `a9da023555f3ca9792069bf0f1062668ecf7b32f`** (single commit, 2026-12-08T17:11:41Z). **Assembly-incomplete: `Challenge.lean` (2 sorry tactics) and `Solution.lean` (2 sorry tactics) both unproved.** `Feasibility.lean`: `total_bound`, `n4_n5_force_a_ge_six`, `w10_impossible`, `w11_feasible` are real proofs (import Init only); **`old_card_tight` (the per-level bound) is the one sorry — NOT proved.** README states Challenge/Solution were never elaborated (need Mathlib; no `lake build` done). **k=12 is a different case from the registered k=17 and k=2 variants.** |

881 notes: link mapping verified live from fc 881.lean: `erdos_881` → 000121;
**both** `variants.two` and `variants.two_of_basis` → 000017. **BEL/LEV/LOW/PLANT
do not occur anywhere** in `Svyable/erdos-881-k12` (grep over the whole clone).
The repo's actual assembly plan is "re-run §§3–7 at w=11 + fork
max-otc/crx-erdos-881", not BEL/LEV/LOW/PLANT — treat that decomposition as
UNVERIFIED/absent for this repo state. 881-k12 is a single-commit scaffold; its
README states `Challenge.lean`/`Solution.lean` were never elaborated (no Mathlib
build on that cell). No Lean builds were re-run by the researcher (Feasibility
exit-0 claims are README/file-header claims, not re-checks).

## 820

teorth: informal `open` (2025-08-31); formal `unformalized`; status `open`
(2025-08-31); formalized `yes` (2026-10-19); forum posts 3, **proof_claims 2**,
proof_claim_posts 2; OEIS A263647; prize no. fc 820.lean live (180 lines).
Palomar API search `q=820` returns exactly one entry (000072) — so 820 is
**not** Palomar-absent.

| Variant | Hypothesis | Thresholds / bounds | Palomar | fc | Svyable |
|---|---|---|---|---|---|
| `Erdos820.H_spec` (API lemma) | n ≥ 1; H(n) = sInf {l \| ∃ k, 2≤k<l ∧ gcd(kⁿ−1, lⁿ−1)=1} | Minimum attained: ∃ k, 2≤k<H(n) ∧ gcd(kⁿ−1, H(n)ⁿ−1)=1 | NONE for this lemma | **Proved, no sorry** (`category API`) | Transplanted verbatim into `Solution.lean` and proved there too (same proof) |
| `Erdos820.H_eq_three_iff` (API lemma) | none (all n, incl. n=0 where both sides false) | H(n)=3 ↔ gcd(2ⁿ−1, 3ⁿ−1)=1 | NONE | **Proved, no sorry** | Not present in Svyable repo (only used implicitly) |
| `Erdos820.H_one_to_ten` (test) | none | H(1..10) = 3, 3, 3, 6, 3, 18, 3, 6, 3, 12 | NONE | **Proved, no sorry** (`category test`) | Not present in Svyable repo |
| `Erdos820.erdos_820` (main question) | H as defined | {n \| H(n)=3} infinite, i.e. gcd(2ⁿ−1, 3ⁿ−1)=1 infinitely often | NONE | `research open`, **sorry**, no link | Not proved; Svyable repo does not attack it directly |
| `Erdos820.erdos_820.variants.log_log_exponent` | ∃ c>0, ∀ ε>0 | Infinitely often H(n) > exp(n^((c−ε)/log log n)) AND eventually H(n) < exp(n^((c+ε)/log log n)) | NONE for this variant as a whole | `research open`, **sorry**, no link | **Lower half only, conditional:** `golden_ratio_lower_of_fan_pollack` in `Solution.lean` (0 sorry tactics) proves the lower half with **c = log φ** assuming hypothesis `fan_pollack_grh` (sorry in `Challenge.lean`). Upper half not covered. See thresholds row below |
| `Erdos820.erdos_820.variants.two_pow_upper` | K(n) = smallest k≥2 with gcd(kⁿ−1, 2ⁿ−1)=1; ∃ c>0, ∀ ε>0 | Eventually K(n) < exp(n^((c+ε)/log log n)) (own constant c, need not match log_log_exponent's) | **PALOMAR-2026-12-08-000072, Mira Leung** (not ours). Repo `miraleung/formal-conjectures-proofs`, project `erdos-820-two-pow-upper` @ `1c0bc1e398939d7f6bb512efbb0c844a60a33041`, registered 2026-12-08T21:34:41Z; theorem `Erdos820.erdos_820.variants.two_pow_upper`; toolchain v4.35.0-rc2; axioms standard. Proof witnesses c via Wigert-type divisor bound + sieve estimate | `research open`, **sorry, NO formal_proof link yet** (grep: zero `formal_proof` in fc 820.lean) | Not addressed by Svyable repo |
| `Erdos820.erdos_820.variants.erdos_lower` | Erdős [Er74b] | ∃ c>0, infinitely often exp(n^(c/(log log n)²)) < H(n) | NONE | `research solved` category **but body still `sorry`** — solved in the literature, unformalized in Lean | Not proved in Svyable repo. **Dec 10 refresh: in the free-variant farm's batch 1 (in flight, not yet certified)** — do not duplicate; farm owns this target until its verdict lands |
| Svyable-only target `Erdos820.erdos_820_golden_ratio_lower` (no fc name) | Fan–Pollack Thm 1.1 (GRH-conditional, Dirichlet L only) + elementary transfer | **c_H ≥ log φ = 0.4812…**, i.e. ∀ ε>0, infinitely often exp(n^((log φ−ε)/log log n)) < H(n). Upgrades best unconditional constant 0.6736·log 2 ≈ 0.4669. Upper half (c_H ≤ log 2, Price 2026, unrefereed) NOT covered | NONE (not submitted) | Absent from fc | **`Svyable/erdos-820` @ `f53fc08999fb9917657aab594cf24e33db985d19`** (2026-12-09T23:32:24Z). **Conditional, not proved:** `fan_pollack_grh` sorry (analytic core open); `erdos_820_golden_ratio_lower` sorry. **Proved pieces:** `Transfer.lean` (`transfer`, `transfer_sq`, `transfer_log`: ω*(n)·log 2 < 2·log H(n)) 0 sorry; `Absorption.lean` (`eventually_absorption[_nat]`: the log 2/2 factor is absorbed by o(1) slack) 0 sorry; `ZeroModulus.lean` (`abs_cpow_of_LFunction_zero`: \|x^ρ\|=√x) 0 sorry but conditional on an explicit zeros-on-the-line hypothesis argument (not imported by Solution). Assembly `golden_ratio_lower_of_fan_pollack` written with 0 sorry tactics but **its elaboration is NOT yet verified** (header: olean-chain check starved Dec 8) |

820 notes: fc 820.lean and teorth 820 are **stale vs. entry 000072**: fc carries
no `formal_proof` link to it, and teorth `formal_status` is still "unformalized"
(last_update 2025-08-31). fc `erdos_lower` is tagged `research solved` yet still
`sorry` — literature-solved, not Lean-proved. Svyable 820 assembly elaboration
unverified by its own header; the conditional assembly is written, not Lean-checked
end-to-end. Mira Leung entry's comparator equivalence was taken from the registry
JSON only.

## 855 — second Hardy–Littlewood

teorth: `open`, last_update 2026-03-14; formal `unformalized`; formalized `yes`,
last_update 2026-01-13 — fields disagree in the source itself (see below);
prize no; oeis [A023193]; forum posts 5; comments "second Hardy-Littlewood
conjecture"; tags [number theory, primes]. Palomar: **NONE** — API `q=855` and
`q=erdos_855` → 0 entries each; MSC 11N05 subject file (42 entries) contains no
"855"; `/repositories/svyable/erdos-855.json` → "Not found". Nearest Palomar hits
for `q=Hardy-Littlewood` are 5 unrelated entries (e.g. PALOMAR-2026-12-05-000001,
second-order HL singular-series average). Registry totals at check: 2433 results
/ 1824 projects (rev 2365).

Svyable/erdos-855 @ `4ed6204dd1dbcfdfddc06e2a4f4ff2ae166f2b19` (Dec 9, 2026
22:24:38 UTC, "Prove both 855 RH variants from RiemannHypothesis alone").
**Correction to prior notes: the SchoenfeldPi conditionality is GONE at this head**
— it replaces the `SchoenfeldPi` hypothesis with Mathlib's `RiemannHypothesis`;
the conditional version survives only in history at `0ab2728`. Current
conditionality is exactly: assumes RH (unproved in-repo; Alpöge's certified proof
is noted in formalization.yaml as "not used or built here"). 0 sorries in the
Solution path.

| Variant | Hypothesis | Thresholds / bounds | Palomar | fc | Svyable |
|---|---|---|---|---|---|
| `erdos_855` — the problem itself: `∀ᶠ (xy : ℕ × ℕ) in atTop ×ˢ atTop, π (xy.1 + xy.2) ≤ π xy.1 + π xy.2` | none (unconditional) | "eventually", i.e. ∃ N, ∀ x,y ≥ N | NONE | fc main: **sorry**, `@[category research open, question, AMS 11]`, no formal_proof link | @ `4ed6204` — **NOT proved anywhere in repo** — no bare `erdos_855` theorem exists; README + formalization.yaml: "Erdős 855 itself is open and is not proved here." |
| `erdos_855.variants.riemann_hypothesis` — CEFVV25 Cor 1.2 | Mathlib's `RiemannHypothesis` as the **only** hypothesis | `(hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x in atTop, ∀ y, (2 + ε) * √x * log x ^ 2 / (8 * π) ≤ y → y ≤ x → π (x + y) ≤ π x + π y` | NONE | **Absent from fc main; exists only in open PR #8223** ("feat(ErdosProblems/855): add RH-conditional variants (Chahal et al.)", head `fc-855-rh` @ `d44020663943244a6912c75edd74ded3d25dd760`, state open, not merged), there **sorry**, `@[category research solved, AMS 11]`. Statement text verified identical to Svyable Challenge.lean (diff of theorem statements: only the docstring differs). No formal_proof link | @ `4ed6204` — **PROVED** in `Erdos855RH/Variants.lean`, 0 tactic sorries in the whole Solution path (`Challenge.lean` carries 2 sorries by design — statements only). Conditional only on the unproved-in-repo `RiemannHypothesis` hypothesis. Axioms per `CheckAxioms.lean`/README: `[propext, Classical.choice, Quot.sound]`. Chain: `piBound_asymp` (∀ δ>0, ∃ x₀, `PiBound ((1+δ)/(8*π)) x₀`, x₀ = max(10^30, exp K), K = 8π·37.386/δ); `theta_large`: `\|θx − x\| < √x·log²x/(8π)` for x ≥ 10^30; `psi_explicit` applies at x ≥ 10^10. Depends on senamakel/conjectures-lean `f34a548` (schoenfeld-rh), Mathlib `fc4f59e`, Lean v4.36.0, GPL-3.0. No `native_decide` in the dependency closure (per README) |
| `erdos_855.variants.riemann_hypothesis_exceptions` — CEFVV25 Cor 1.5 | Mathlib's `RiemannHypothesis` only | `(hRH : RiemannHypothesis) : (fun X => (((Finset.Icc 2 X ×ˢ Finset.Icc 2 X).filter fun p => p.2 ≤ p.1 ∧ π p.1 + π p.2 < π (p.1 + p.2)).card : ℝ)) =O[atTop] fun X => (X:ℝ)^(3/2:ℝ) * log X ^ 2` — i.e. #{2≤y≤x≤X : π(x+y) > πx+πy} ≪ X^{3/2} log²X | NONE | **Absent from fc main; open PR #8223 only**, there **sorry**, `@[category research solved, AMS 11]`. Statement identical to Svyable Challenge.lean | @ `4ed6204` — **PROVED** in `Erdos855RH/Variants.lean` (via `exceptions_of_piBound` + `piBound_asymp` at δ=1), same 0-sorry / standard-axioms / RH-only status as Cor 1.2 |

855 notes: **head `4ed6204` has NO CI verification.** The repo's only recorded
Actions run is PR #1's failed run 48127472640 (head `802007f`, pull_request event,
Dec 8 18:12 UTC, conclusion failure); `main` has **no `.github/workflows`
directory at head** (verified via `ls-tree`) — the workflow lives on branch
`readiness/erdos-855-toolchain-rc2` / open PR #1. README's "clean clone builds
with `lake build`" is a local claim, not CI-backed; formalization.yaml also says
"Comparator not yet run". **Provenance flag (UNVERIFIED, needs a check):** a
web-search snippet (erdosproblemaday.com report on 855) states arXiv:2503.02766
(CEFVV25) is **withdrawn** — "a critical inequality has the wrong direction and
the proof does not appear fixable" — while fc PR #8223 says it is "Published in
Acta Arith. (2026), doi:10.4064/aa250808-4-11". The Svyable proof is a direct
argument from Schoenfeld's bound and "does not follow the paper line by line"
(formalization.yaml), so a withdrawn paper would not by itself invalidate the Lean
proof, but the publication/withdrawal status should be verified before citing
CEFVV25 as published. The 855 axiom audit and "0 sorry in Solution path" rest on
the repo's `CheckAxioms.lean`/README/formalization.yaml claims plus grep — no Lean
run by the researcher.

## 985 — prime primitive roots

teorth: `open`, last_update 2025-08-31; formal `unformalized`; formalized `yes`,
last_update 2025-09-07 — fields disagree in the source itself; prize no; oeis
[A002233, A219429, A103309, possible]; forum posts 2; tags `[number theory]`.
Palomar: **NONE** — API `q=985` and `q=erdos_985` → 0 entries; MSC 11A07 subject
file (41 entries): "985" hits are only OEIS A363985 (unrelated) and a repo-name
substring; `/repositories/svyable/erdos-985.json` → "Not found". Nearest real
entry: PALOMAR-2026-12-09-000042 "Hooley's Theorem on Artin's Primitive Root
Conjecture under ERH" (different result).

Svyable/erdos-985 @ `bb2e01d72bbbfcd48129f94cf37ab7d36081148b` (merge PR #2, Dec 9
01:26:06 UTC — CI `verify` SUCCESS at head). **Dec 10 refresh: main head is now
`def0557ecea862a2aa2e92da623887922a75a31d`** (PR #3 merged, "weak Bach (3)/(4) in
exponent-2 form from the explicit-formula core" — Bach Lemma 1 in exponent-2 form
from the proved explicit-formula core; full `bach_lemma1` still sorry; **sorry
count unchanged at 17** per the merge commit message; CI verification pending at
that head). **New PR #5 opened Dec 10 23:26:03Z, "Robin omega caps for the 985
assembly (primorial bounds at 10^43/10^47/10^49)"** (head `b0204d53`), still open.
**Free-variant farm batch 1 (in flight): `erdos_985` + `two_three_five_primitive_root`
are farm targets — do not duplicate.** **NOT proved** — Challenge statement
sorry; Solution assembly is real proof text from `erdos_985_sqrt_bound` +
`finite_check_le_2791`, both sorry-marked. Tactic-sorry count **17 total** (grep
`^\s*sorry\s*$`: Challenge 3, Solution 13, FiniteCheck 1, ZeroAbsPow 0 — matches
`formalization.yaml` sorry_count 17 and the CI sorry-count gate; CI run
48202438663 SUCCESS on `d1255b2`). **Lean-checked proved** (exit 0, standard
axioms, per `research/985-MICRO-TRACE.md` + yaml): `zero_abs_pow` (‖x^ρ‖ = √x
for Re ρ = 1/2), `log_p_ge_20` (20 ≤ log p for p ≥ 10^9), `mtt16_thm2_algebra`
(s ≤ (8/5)·w·L from s²/2 ≤ s/20+3+(7/9)·w·s·L, s≥33, w≥1, L≥20).
**Sorry-marked in Solution (13):** `grh_import`, `bach_lemma1`,
`cBach_le_seven_ninths`, `primitiveRoot_indicator`, `mtt16_theorem2_aux`,
`mtt16_theorem2`, `robin_omega_bound`, `mtt16_corollary2`,
`mtt16_sieve_inequality`, `mtt16_corollary4`, `mtt16_algorithm1`,
`finite_check_le_2791`, `erdos_985_sqrt_bound`.

| Variant | Hypothesis | Thresholds / bounds | Palomar | fc | Svyable |
|---|---|---|---|---|---|
| `erdos_985` — problem as posed: `∀ᵉ (p : ℕ) (hp_prime : p.Prime) (hp_nontrivial : p ≠ 2), ∃ q, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1` | none as stated (in the literature: GRH for Dirichlet L-functions + finite check) | q < p for every odd prime p; sharp form ĝ(p) < √p − 2 only for p > 2791 (false for small p: ĝ(3)=ĝ(5)=2) | NONE | fc main: **sorry**, `@[category research solved, question, AMS 11]`, no formal_proof link. Docstring: under GRH least prime primitive root < √p − 2 for p > 2791 [MTT16 Thm 1]; finite computation covers odd p ≤ 2791; GRH proved [Al26] | @ `bb2e01d`: **NOT proved** — Challenge statement sorry; Solution assembly is real proof text from `erdos_985_sqrt_bound` + `finite_check_le_2791`, both sorry-marked. **Dec 10 refresh: free-variant farm batch 1 (in flight)** |
| `erdos_985_sqrt_bound` (Svyable-only, MTT16 Thm 1; no fc counterpart) | GRH for Dirichlet L-functions (via `grh_import`, see below) | `∃ q : ℕ, q.Prime ∧ (q:ℝ) < Real.sqrt p - 2 ∧ orderOf (q : ZMod p) = p - 1`, for p prime with **2791 < p** | NONE | **Absent from fc** (fc has no sqrt-bound theorem — confirmed by the repo's own Dec 9 statement-match note and live fetch) | @ `bb2e01d`: **NOT proved** — Challenge sorry; Solution assembly has **1 remaining sorry** (nonemptiness of the prime-primitive-root set, needs Dirichlet's theorem on primes in AP); depends on `mtt16_theorem1`, itself assembled from sorry-marked `mtt16_corollary4` + `mtt16_algorithm1` |
| `leastPrimePrimitiveRoot_lt_sqrt` (Svyable-only infimum form) | GRH (via `grh_import`) | `(leastPrimePrimitiveRoot p : ℝ) < Real.sqrt p - 2`, p prime, 2791 < p; `leastPrimePrimitiveRoot p := sInf {q \| q.Prime ∧ orderOf (q : ZMod p) = p - 1}` (sInf ∅ = 0 by convention) | NONE | **Absent from fc** | @ `bb2e01d`: **NOT proved** — defined as `mtt16_theorem1`, assembled from sorry-marked lemmas |
| `erdos_985.variants.two_three_five_primitive_root` — Heath-Brown: at least one of 2, 3, 5 is a primitive root for infinitely many primes p | none (unconditional, in the literature) | `Set.Infinite {p : ℕ \| p.Prime ∧ (orderOf (2 : ZMod p) = p - 1 ∨ orderOf (3 : ZMod p) = p - 1 ∨ orderOf (5 : ZMod p) = p - 1)}` | NONE | fc main: **sorry**, `@[category research solved, AMS 11]`, no formal_proof link | @ `bb2e01d`: **OUT OF SCOPE, untouched** — explicitly excluded in `Challenge.lean` TODO comment (needs RH for Dedekind zeta functions of Kummer fields, not covered by the Dirichlet-L GRH import). No statement of it in the repo. **Dec 10 refresh: free-variant farm batch 1 (in flight)** |

985 bounds and blockers (from `Solution.lean` firsthand): **Target bound:** ĝ(p) <
√p − 2 for p > 2791; Thm 2: ĝ(p) ≤ ((8/5)(2^ω(p−1) − 1)·log p)² for p ≥ 10^9
(aux: √x ≤ (8/5)(2^ω(p−1)−1)·log p for 1099 ≤ x < ĝ(p)); Cor 2: except
possibly p ∈ (25·10^14, 10^43) [= (2.5·10^15, 10^43)], ω(p−1) ∈ [7,28]; Cor 4:
except ω ∈ {12,13,14}; Algorithm 1: 61,114 + 6,916 + 0 = **68,030** exceptional
primes. **`bach_lemma1` (BLOCKER, sorry):** (3) `|∑_{n<x} Λ(n)(1−n/x) − x/2| ≤
√x/20 + 3`; (4) `‖∑ Λ(n)χ(n)(1−n/x)‖ ≤ c(p,x)·√x·log p`, x ≥ 1, χ ≠ 1;
`cBach p x = (2/3)(1 + 2/√x + 3/x^{3/2})(1 + (5/3)/log p) + (log x +
2)/(√x·log p)`; `cBach ≤ 7/9` for p ≥ 10^9, x ≥ 1099 (sorry). Needs explicit
formula for L(s,χ) + zero-counting N(T,χ) + contour integration — none in Mathlib
per README §5. **`grh_import` (sorry-marked stand-in, NOT a real import):**
`theorem grh_import : DirichletLNonvanishingRightOfHalf := by sorry`, restating
lsernau/grh-lean `grh-compact/src/Main.lean:8` (`LFunction_ne_zero_of_half_lt_re`).
Real `[[require]]` of grh-compact **blocked by toolchain mismatch**: grh-compact
pins v4.35.0 + mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; this project pins
v4.35.0-rc2 + mathlib v4.35.0-rc2 (`lakefile.toml` lines 21–30). Do not present as
proved. **Finite check:** Python-validated (405 odd primes ≤ 2791, max ĝ(2791) =
53); Lean checker written in `FiniteCheck.lean`; `finite_check_985_kernel :
finiteCheck985 = true := by native_decide` is in the file and CI elaborates
`FiniteCheck.lean` standalone — but the soundness bridge `finite_check_sound` is
the 1 sorry in that file, and `finite_check_le_2791` in Solution is sorry.
**Robin's ω bound (sorry):** `ω(n) ≤ 1.385 · log n / log log n` for n ≥ 3 — not
in Mathlib. README staleness: `README.md` §6/§7 still say "Lean-checked: nothing
yet", `mtt16_thm2_algebra` "not Lean-checked", and "14 in Solution.lean" —
contradicted by `research/985-MICRO-TRACE.md`, `formalization.yaml`, and commit
`4dbef62` (CI run 48202438663 SUCCESS): Solution.lean elaborates exit 0 with **13**
sorry warnings; `mtt16_thm2_algebra` is Lean-checked for the first time; sorry
recount 19 → 17. The yaml is the current record; the README §6/§7 text is stale.
Same staleness for the finite check ("`native_decide` NOT yet run", but the file
contains it). fc mirror staleness: firsching.ch's rendering of fc 985 shows
`erdos_985` as `category research open`; live fc main says `research solved`.
The mirror is pinned to an old fc commit (bb1c69d, Jul 2026) — use live main.

## Outside top-10 scope — Dec 10 refresh notes (no scoreboard change)

**Mira watch.** Mira Leung registered five entries overnight Dec 10 (all in
`recent.json`, verified live): PALOMAR-2026-12-10-000001 "Disproof of Green's Open
Problem 85 (Carbery's Rectangle Problem)" (00:14:46Z), 000002 "Proof of Erdős
Problem 620 (Erdős–Rogers Function f_{3,4}(n))" (00:39:02Z), 000003 "Existence of
a Periodic Golay Pair of Length 106" (00:57:38Z), 000004 "Proof of OEIS A180017
Conjecture" (01:13:28Z), 000005 "Disproof of Erdős Problem 394 (Erdős–Hall
Conjecture)" (01:25:37Z). Plus Dec 10 000007 "Erdős Problem 160 (Improved Upper
Bound)" (Mira Leung, 02:05:50Z) and 000052 "Cramér (1936) Prime Gap and
Mean-Square Prime Gap Bounds under the Riemann Hypothesis" (Skyler Niedzielski,
18:36:47Z) — whose compared theorems include
`Erdos233.erdos_233.variants.upper_bound`. None of these is a top-10 problem;
the scoreboard is untouched.

**930 (not top-10 scope).** fc fork PRs #27 ("Research(930): Batch 4 — exponent-uniform
compression via valuation-one exclusion", branch `research/erdos930-batch4-no-singleton`)
and #28 ("Research(930): Batch 6 — bounded-coefficient reciprocal-prime resonance",
branch `research/erdos930-batch6-reciprocal-resonance`) were both opened Dec 10 and
are still open. 930 stays out of the scoreboard.

## Biggest surprises

1. **820 has a Palomar entry nobody told the matrix about.** PALOMAR-2026-12-08-000072,
   Mira Leung, `two_pow_upper`, registered Dec 8 — while fc 820.lean carries no
   `formal_proof` link to it and teorth still says "unformalized". The entry is
   real (registry JSON); the two public trackers are stale.
2. **881 already has two entries by other people** (000017 Bruce Lee, Nov 9;
   000121 Max Guillabert, Dec 3) covering all three fc variants. Our k=12 case
   is a different case — and its per-level bound (`old_card_tight`) is a sorry,
   not proved as previously believed. BEL/LEV/LOW/PLANT do not occur anywhere in
   `erdos-881-k12`.
3. **514's PR body contradicts its own file.** PR #8514's body says part (ii)
   "has no precise claim and is not stated"; the head-branch file states
   `length_bound` precisely. The (ii) repair PR #2 is **MERGED** (main 6a15167)
   and Sven **re-submitted aa6bc7e as a new Palomar submission Dec 10 00:01:09Z**
   (verification run 48435877059 passed) — if it is registered, the six variants tracked here will all have coverage. This does not count the separate four-threshold expansion.
4. **517: `fejer` proved Dec 10, replay flipped red → green.** PR #26 merged
   22:04 UTC ("§3 assembly: Biernacki's Fejér variant, unconditional"); main head
   is now `8276a8b`. The old replay failure (LeanExport panic: `fejer_of_finite_order`
   listed in `comparator.json` but not declared in `Challenge.lean`, run 48416863692
   at head `5493e79`) is gone at the submission snapshot: package branch
   `palomar/fejer-submission` @ `223ae00f` declares exactly its three compared
   theorems in `Challenge.lean`, and replay run 48660079655 + "Verify Lean proof"
   run 48660090782 both succeed at that head. Palomar submission pending Sven's
   click (form prepared 16:25 CST, window expired ~16:40, click status unknown).
   PR #19 (weak derivative bound) still open, Sven's decision.
5. **855 changed hypotheses under us.** The SchoenfeldPi conditionality is gone
   at head `4ed6204` — both RH variants are now proved from Mathlib's
   `RiemannHypothesis` alone. But main has **no CI at all** (no workflows
   directory), The journal version of CEFVV25 is published; see below.
6. **1168 is 18/19 proved, submitted, still 0/19 registered** — verification run
   48655491990 PASSED Dec 10 21:48:36Z, automated review queued as of 23:02 UTC.
   And the fc port branch mystery is resolved: `svyable/1168-under-gch-proof`
   is 404 on `Svyable/erdos-1168` but EXISTS on `Svyable/formal-conjectures` at
   `356751ee` — the earlier entry conflated the two repos. Main is 18 commits
   ahead of the submit snapshot.
7. **30's Hou–Zhao attack is further along than a scope.** Open PR #4 has
   exact-rational certificates down to γ = 0.942837379248193 (m=128, CI green; re-verified exact Dec 10); PR #3
   records a hybrid verdict of "no gain". The catalog best is 0.942809048611 [Nutz26] — PR #4 is second-best, not the record.
8. **460's density-one result is written-only.** Only the proper-only package
   (5 theorems) + oscillation are Lean-proved; the density-one divergence, the
   split-concentration refutation, and the M_D sign are written-only or open.
   Full pointwise divergence has no Lean theorem stating it.

## Source disagreements

- **teorth vs itself.** `formal_status: unformalized` coexists with
  `formalized: yes` in the entries for 517 (2025-12-29), 855 (2026-01-13), 985
  (2025-09-07), and 1218 (2026-12-01). The two fields track different things
  (statement file existing vs solution formalized-and-digested), but the file
  never says which. 514's whole entry is stale (last_update 2025-08-31) despite
  two Dec 8 registrations. 30's `formal_status` is "unformalized" (2025-08-31)
  despite two registrations linked from fc. Treat teorth's `formal_status` as
  unreliable for any problem with Dec 2026 activity; the per-field dates are
  the tell.
- **fc category ≠ proved.** "research solved" labels sit on `sorry` bodies in
  fc for: 30 `singer`, `isEquivalent_sqrt`; 517 `fejer`; 820 `erdos_lower`;
  1218 `same_first_target` (linked, but body sorry). The category marks the
  mathematical literature status, not a Lean proof. Only a `formal_proof`
  annotation (or a proved body) means Lean-proved.
- **855 publication status.** The [Acta Arithmetica publisher record](https://doi.org/10.4064/aa250808-4-11) confirms the journal version (223(2), 185–196, published online April 1, 2026). Cite that version; an arXiv posting's status does not determine whether the journal article is published.
- **517 replay vs build.** `lake build` green, Comparator replay red — a
  packaging/config mismatch (missing declaration in `Challenge.lean`), not a
  proof failure. The repo's own NOTES.md anticipates this class of issue.
- **1168 metadata lag.** `formalization.yaml` at submit commit 6f86db4 cites CI
  run 48018382570 at 22c316d, while replay 48434413109 at exactly 6f86db4 is
  SUCCESS; main-head yaml cites yet another run (48008550981). The submit
  snapshot is frozen while main moved 18 commits ahead.

## Unverified / not re-checked

- Palomar absence ("NONE") is "no entry found by all checkable means", not a
  proven negative — no full-registry enumeration endpoint exists.
- No researcher re-ran a Lean build on current heads (except where a CI/replay
  run is cited); "proved" rests on 0-sorry greps + cited CI/replay conclusions.
- 1168 automated-review-queued status (23:02 UTC) was not re-verified in this
  refresh — the Palomar status page is JS-rendered; the registry API confirms
  only that no 1168 entry exists yet.
- 30 `isEquivalent_sqrt`: farm batch-1 BLOCKED verdict is per the Dec 10 brief;
  the exact blocker was not found in the local erdos-30 clone (farm branch has
  no additional commits) and is unrecorded here.
- 517 Palomar submission click status unknown (form window expired ~16:40 CST);
  514(ii) registration re-checked live via registry API (0 matching entries).
- 514: failure run 48216040374 not fetched directly (known from repair PR #2's
  body); exact statement of 000043's `variants.cardinal_threshold` (name only);
  byte-identity of fc `length_bound` vs 514-ii `length_variant`; byte-identity
  of fc `same_first_target` vs Komjáth variant (1218); submitter identity beyond
  author name + `"relationship": "maintainer"` in registry JSON.
- 30: forum constant 0.94325 (Madeiros) still unverified; nyapi fc-equivalence claim (no proof file
  in their repo). PR #4's γ re-verified exact (Dec 10); catalog best 0.942809048611 [Nutz26] verified from the Tao optimization catalog.
- 460: internal certification of Li's ported analytic dependency beyond the
  "Analytic comparator audit" job's success at head.
- 517: contents of fc PRs #9698/#9697/#3202/#2680 beyond title/state/head SHA;
  contents of #16 auxiliary modules beyond the 0-sorry grep; basis for teorth
  517 `formalized: yes` (2025-12-29).
- 820: Mira Leung entry's comparator equivalence (registry JSON only); Svyable
  820 assembly elaboration (unverified by its own header).
- 855: axiom audit and 0-sorry rest on repo claims + grep (no Lean run by the researcher); the journal publication is confirmed above.
- 881: fc PR numbers #9223/#7858 not verified against GitHub.
- 985: 985 Lean-checked claims rest on CI-green runs + micro-trace (read, not
  re-run).

## Sources (all fetched live 2026-12-09/10; Dec 10 17:30 refresh: `gh api` on
Svyable/erdos-517, erdos-1218-palomar, erdos-985, erdos-1168, formal-conjectures
(PRs #27/#28, branch `svyable/1168-under-gch-proof`), PalomarSubmission runs
48660079655 / 48660090782 / 48655491990; registry API `q=514`, `q=1168`,
`q=233`, `recent.json` rev 2430; local `~/workspace/erdos-cook/erdos-30` clone
for the Singer blocker)

- teorth/erdosproblems `data/problems.yaml`, raw GitHub main (md5
  `cad15efef5f57aeaf2d98eb9cf74f4e9`).
- teorth/optimizationproblems (Tao's optimization-problem catalog): `constants/5a.md` and `teorth.github.io/optimizationproblems/constants/5a.html` — exact certificates for the Sidon constant (see the 30 Hou–Zhao row).
- google-deepmind/formal-conjectures main: `FormalConjectures/ErdosProblems/{30,517,820,855,881,985,1168,1218}.lean`;
  514 via open PR #8514 head branch; 460 verified 404; 855 variants via open PR
  #8223 head `fc-855-rh @ d44020663943244a6912c75edd74ded3d25dd760`; 517
  finite-lower-order via open PR #9698 head `a01cccce634beb01cc97bd8c0382644b04e53f8b`.
- Palomar registry JSON: `data.palomar-registry.org/entries/<ID>-v1.json`,
  `api/v1/results`, `recent.json`, `feed.xml`; entry pages via search-indexed
  text (HTML pages are JS-rendered).
- Svyable repos at the SHAs stated in each table (verified via `gh api` +
  fresh clones; 1168 package read at 6f86db4 including `formalization.yaml`,
  `comparator.json`, and `Challenge.lean` in full).

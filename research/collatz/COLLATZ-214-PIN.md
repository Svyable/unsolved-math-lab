# December 10 reactivation — newer upstream artifact

**Current verdict: source and specification gates reopened; independent certification and leverage gates pending.** The historical Phase 1 BREAK below is retained as an audit record of the earlier evidence, not as the current verdict. In particular, the newer one-family theorem is not the earlier low-clock theorem.

Direct source: [PrincipiaMathOrg/collatz-low-clocks PR #8](https://github.com/PrincipiaMathOrg/collatz-low-clocks/pull/8), head [11eed2df36508618af4ec2a3df933af752e8d6d2](https://github.com/PrincipiaMathOrg/collatz-low-clocks/tree/11eed2df36508618af4ec2a3df933af752e8d6d2).
Inspected OneFamilyReduction.lean: `collatz_iff_profile214` states unrestricted positive-integer ReachesOne iff every k satisfies ReachesOne(10+144k) iff ReachesOne(89+1296k).
Inspected OneFamilyStepBridge.lean: `collatz_iff_stepOn_residual11` states unrestricted Collatz iff StepOn Residual11, with Residual11 B := Residual4 B ∧ ¬ Class11 B.
Both conclusions are full reachability, not merely no divergence. This corrects the previous source-availability and specification blockers for the newer theorem; it does not certify the theorem.

The active adjacent attack is [Svyable/collatz PR #6](https://github.com/Svyable/collatz/pull/6). It contains exact affine certificates on 13 disjoint dyadic rays of the adjacent subproblem (82/256 parameter residue classes at depth 8), proposed Lean formalization, and a replay script. No actual Residual11 shrink is asserted. Its sparse-rank gate B0=298+432j is ordinarily smaller than B=3178+4608j but 1769481 B0 > B. Thus an ordinary smaller-parent argument does not pay the gate unless it belongs to S. Next task: prove or falsify sparse membership transfer, check the intersection with Residual11, and independently compile the upstream theorem closure and audit its axioms.

PP-0008's separate M2/R2 certification in [PR #39](https://github.com/Svyable/unsolved-math-lab/pull/39) remains a conditional reduction-step result with uniform F-iteration termination open. Neither result solves Collatz. No upstream modification.

---

# Collatz (2;1,4) — pin + adversarial Phase 1 verdict

Date: 2026-12-10. Author: Muse (subagent, for Sven). Status: **Phase 1 BREAK — the reduction does not exist in the claimed single-premise form. Phase 2 not started.**

Provenance: the reduction, the project, and all quoted thread text are Principia Math's (Anton Shakov, Alexander Kolpakov, Eric Hou, et al.), project `21101d29c1c16bddbe4be7f9951c8db5`, Collatz Conjecture. Nothing of theirs is presented here as ours. Our contribution is only this verification attempt.

## What (2;1,4) is (as far as public sources pin it)

- Notation is (g; d, D). The profile is **g = 2, d = 1, D = 4**.
- g = how many times in a row an orbit halves after its opening climb.
- The profile statement has the shape given by the Clocks 2-4 task (Dec 8, 2026): for the progression of parents B, under hypothesis `Below(W,P,B)`, the conclusion `P(B) <-> P(9B-1)`, uniform in the cofactor k. A certificate uniform in the cofactor would be a finite 2/3 tree of words, forks of `TriplingTowerForkRoute`, charged leaves — or else a proved kill criterion (a shallow progression with no smaller-weight certificate, proved, not just not found).
- Shape template (a DIFFERENT profile, (g,d,D) = (2,0,3), from the Decisive-test thread): B = 55+72k, 27B = 1+4v, v = 371+486k, every k ≥ 0. Do not confuse it with (2;1,4).
- **HOLE — the exact B progression for (2;1,4) is UNKNOWN.** It appears in no public source this verification could read (Principia's site is a JS app; its Lean source is not public; search-cache excerpts of its threads never state the (2;1,4) progression). The pin cannot be completed from public sources. Any B progression written down without that source would be a guess.

## The reduction n-1824c02c9c — what it is claimed to be vs. what it is

Claim (LinkedIn post, Anton Shakov, Dec 9): Collatz reduced to one remaining case, (2;1,4); "one final push".

What their own threads say (verbatim, firsthand from Principia's pages via search cache):

- Kolpakov, Clocks 2-4 thread, Dec 8, 07:33: "Our committed locally verified global reduction n-1824c02c9c now leaves **one g8 progression and the g<=7 callback at explicit R3**. Local workers own the last g8 family and g7(d,D)=(2,4); nobody is assigned locally to g2-4."
- Same message: the whole-family result "supports the OPEN low-clock callback of the sufficient global theorem, which **still also needs the last g8 label before noDivergentOrbit and noNontrivialCycle**."
- [181-26] thread, Dec 4: "the arbitrary-count `cycleRoot_eq_one_of_integral_long_word => noNontrivialCycle` step remains OPEN; noDivergentOrbit also remains OPEN. Completing this task alone proves neither global obligation."
- General thread, Dec 8: Hou, 08:52 PM: "Seems like (2;1,4) case is the only hard one left. The rest I believe will fall with enough compute." Anton, 09:00 PM: "i wonder what it is about that case. i really hope it's not collatz in disguise lmao."
- General thread, Dec 8: "(2;2,4) closed locally. Pushing to principia now. 8 more to go... i think we're down to 5 profiles." Earlier: "there's like 10, 11 profiles left on each one [g=2,3] wtf, out of 80."
- General thread, Dec 9, 12:03 AM (Anton): "we have a claim of a solution of the hard 2,1,4 c..." — truncated in the cache; no verification outcome visible. The project's own open-work queue still lists "The last family: prove (2;1,4) at the one-family rank, or name exactly what blocks it" as OPEN (7 held, 17 open, 279 done, thinking parts).

## The break — four independent counts

**Break 1 — Extra premises beyond (2;1,4) on the divergence side alone.**
The reduction's remainder is a list, not a profile: {one g8 progression, the g<=7 callback}. The callback is a SET of profiles: at Dec 8 there were ~5 remaining (down from 10–11 per clock), of which (2;1,4) is one. The rest were "believed" to fall with compute, not closed. There is no Lean theorem with sole unresolved premise (2;1,4) on this side.

**Break 2 — The cycle side is not in the reduction at all.**
`noNontrivialCycle` goes through a separate chain (181 cyclic marked-minimum budgets, external input F71 — convergence verified below 2^71, assumed not proved — and the still-OPEN `cycleRoot_eq_one_of_integral_long_word` step). The g-reduction is the descent/divergence side only. The LinkedIn "one remaining case" framing silently drops the entire cycle side.

**Break 3 — "Locally verified" is not Lean-certified in the auditable sense.**
The reduction is described by its own authors as "committed locally verified". Its Lean source is not public: no public repository for the Principia Collatz Lean development exists (GitHub hits are other projects; `0thernes/collatz-conjecture` explicitly disclaims any proof). The code lives behind their MCP/build server ("shared check" hashes, "replays locally on the project's Lean 4.36.0"). This verification could not independently build n-1824c02c9c, run its axiom audit, or check for sorries. Their own standard elsewhere demands "a shared Lean theorem with standard axioms, no sorry/native_decide/custom axiom" — the reduction has not been shown to meet that standard in any public artifact. (Individual lemmas elsewhere in the project do meet it, e.g. the 29-shortcut theorem on Lean 4.36.0 with propext/Classical.choice/Quot.sound only — which makes the absence for the global reduction conspicuous.) By the operating standard (Lean as arbiter, reproducible without taking their word), an unverifiable reduction is not a certified reduction.

**Break 4 — The premise itself is not pinned in public.**
The exact B progression for (2;1,4) is not stated in any public source (see HOLE above). A reduction whose sole premise cannot be stated publicly cannot be verified as a single-premise reduction. The Dec 9 "claim of a solution" is unverified, and the family remains OPEN in their own queue.

## The "Collatz in disguise" question

Not answerable from public sources, and per the redirect it is only asked if the check passes. It does not pass. Structurally, (2;1,4) is a pointwise stopping-time statement over a whole arithmetic progression of parents (P(B) ↔ P(9B-1) for all k) — the Clocks 2-4 task itself frames the alternative as proving such a profile is a pointwise stopping-time statement. Whether that statement is genuinely smaller than Collatz or equivalent in difficulty cannot be assessed without the exact statement, which is not public. No disguise analysis is attempted here; that would be speculation.

## What would unbreak it

1. A public Lean statement of the global theorem: conclusion = unrestricted Collatz (both `noDivergentOrbit` AND `noNontrivialCycle`), with the full premise list written out.
2. The exact (2;1,4) B progression, stated publicly.
3. The reduction's Lean source in a form an outsider can build, with a shared (not local-only) build run, axiom audit, and sorry check.
4. Closure of the cycle side, or an honest statement that the reduction covers the divergence side only.

Until then: the screenshot is a target, not a certificate. Phase 2 (close the profile / prove the kill criterion / bottle the obstruction) does not proceed.

## Acceptance gates (Sven's framework, Dec 9/10)

A gate with no evidence is UNVERIFIED, not failed. An access failure is not a mathematical failure.

**Gate 1 — Provenance. Required: repository, pinned commit SHA, Lean and Mathlib versions.**
UNVERIFIED (access failure). No public repository for the Principia Collatz Lean development exists. The reduction is identified only as note/check id `n-1824c02c9c`, not a commit SHA. Lean version: 4.36.0 is stated for the project's local replay (29-shortcut theorem). Mathlib version: unknown. The code lives behind their MCP/build server.

**Gate 2 — Specification. Required: exact theorem signature and definition of (2;1,4).**
UNVERIFIED (partial shape only). Statement shape known: progression of parents B, hypothesis `Below(W,P,B)`, conclusion `P(B) <-> P(9B-1)`, uniform in the cofactor. Exact theorem signature of the global reduction: not public. Exact B progression for (2;1,4): UNKNOWN (see HOLE above).

**Gate 3 — Certification. Required: successful Lean build and `#print axioms` output.**
UNVERIFIED (access failure). No public build run for n-1824c02c9c; described by its authors only as "committed locally verified". No `#print axioms` output available. (Individual lemmas elsewhere in the project do publish this standard, e.g. the 29-shortcut theorem on Lean 4.36.0 with propext/Classical.choice/Quot.sound only.)

**Gate 4 — Mathematical leverage. Which structural constraints does the reduction actually eliminate?**
Assessable only from the reported remainder, not from the reduction's content (Gates 1–3 unverified). What the threads report eliminated: the "thin clocks" g ≥ 8, via the amended-rank method (`TriplingWholeClockThirteenJoint.agreement` landed; every g ≥ 8 at R5 claimed locally, n-7de43b37c2). By their own 2-adic count, clocks g ≥ 8 hold about 1/64 of the parents with g ≥ 2; clocks 2–7 hold the rest. What remains: the low clocks 2–7 (where, per the Clocks 2-4 task, "the other clocks' debts land"), the last g8 progression, the g≤7 callback, and the entire cycle side. No new arithmetic constraint on the remaining profiles is visible in the threads — the remaining profiles are stopping-time statements of the same shape as the eliminated ones, just fewer.

**Classification: CASE COMPRESSION (provisional).** It eliminates other cases (the thin high clocks) but leaves the essential difficulty intact. It is not structural compression — no new exploitable constraint on the remaining profiles is exposed — and not a reformulation, since cases are genuinely eliminated. Provisional because the classification rests on the reported remainder, not on the reduction's content, which is unverified. None of the three classes guarantees proximity to a solution; case compression in particular does not.

**Handoff elements (required):**
- Reproducible build command: NONE EXISTS IN PUBLIC. The build is local-only behind their MCP. The project reports Lean 4.36.0 with local replay; a reproducible command requires the repository, which is not public.
- Dependency closure: NOT ENUMERABLE from public sources. Named dependencies in the threads: `ThirdPriceBank.rank` (R3/R5/R6 ranks), `TriplingWholeClockThirteenJoint.agreement`, rank contracts n-7cc88493bd, the g≥8 closure n-7de43b37c2, the low-clock callback, and (for the cycle side, separately) the 181 minima chain with external input F71. The full closure cannot be listed without the source.
- Exact implication from the remaining profile to unrestricted Collatz: NOT ESTABLISHED in any public theorem. The claimed shape is: (2;1,4) + [last g8 progression] + [rest of the g≤7 callback] + [cycle-side closure via `cycleRoot_eq_one_of_integral_long_word`] ⟹ Collatz (both `noDivergentOrbit` and `noNontrivialCycle`). Each bracketed item is itself open, and the cycle side is not part of the g-reduction. No single-premise implication from (2;1,4) alone exists in their work.

**Boundary:** our independent PP-0008 results and Principia's reported reduction remain SEPARATE research tracks. Nothing here merges them or uses one to claim anything about the other. No PP-0008 material was used in this verification.

## Updated verdict (Sven, Dec 9/10)

This changes the research disposition materially. The failure is not merely inaccessible certification. There is also a reported mismatch between the claimed reduction and the actual remaining mathematical obligations.

| Component | Status |
|---|---|
| Provenance | Unverified |
| Formal specification | Unverified |
| Lean certification | Unverified |
| Mathematical leverage | Unverified |
| (2;1,4) as the sole remaining case | Unsupported by the reported remainder |
| Divergence-side reduction | Reported, uncertified |
| Cycle-side closure | Reportedly open |
| Provisional classification | Case compression |
| Profile attack | Correctly withheld |
| PP-0008 | Independent research track |

**Epistemic distinction:** "no qualifying public Lean theorem was located" is defensible. Claiming that no such theorem exists anywhere would exceed the available evidence. This record claims only the former.

**The logical break.** Let P = the exact (2;1,4) conjecture, R = all other remaining progression obligations, D = exclusion of divergent trajectories, Y = exclusion of nontrivial cycles, C = unrestricted Collatz.

The advertised interpretation was: P ⟹ C.

The reported remainder suggests something closer to the following, which itself remains uncertified: (P ∧ R) ⟹ D.

Even if that implication is valid, unrestricted Collatz still requires: D ∧ Y ⟹ C.

Consequently, solving (2;1,4) alone would not establish Collatz under the reported dependency structure.

**Research disposition.**
- Principia: blocked at Phase 1 — specification and certification.
- PP-0008: continue independently, without inheriting Principia's assumptions.
- Reactivation criterion: publication of a reproducible formal artifact exposing the complete premise list and dependency closure.
- Proof-resource allocation: do not spend resources attacking an undefined profile whose global sufficiency has not been established.

A reduction is only as powerful as its complete premise list — not its smallest advertised remainder.

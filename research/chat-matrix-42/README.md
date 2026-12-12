# Chat matrix 4.2 — every aspect, daily

Sven, Dec 11 2026 21:34 CST: "Improve every aspect so chats next matrix daily says 4.2 star or better."
Earlier same evening: "respond with like 4x more" substance, then corrected: that was ~20x, keep the energy.
This file is the operating fix. Scores are earned by evidence, never assigned by vibes; the validator
rejects a 4.2 claim that its own rows do not support.

## Audit of tonight (honest baseline)

Contribution matrix (Dec 11 evening): leading upstream 4.1 (Bellman contraction, merged), five open
MathEconLib PRs exact-head CI green, stochastic continuation 3.7. Capability averages: leverage 4.56,
rigor 4.34, adoption 4.05, formalization 3.96, impact 3.78, depth 3.73, originality 2.69.
Chat failures tonight were not math failures: (1) one-line acks under-explained steering decisions;
(2) one 20x wall over-explained; (3) percent figure (Tao endpoint 4.90%) needed correction to 2.6374%;
(4) MathEcon drafts 17-20 shipped to PR before local build, all four failed build on merge pass;
(5) "our merge??" — watch alerts must label whose result it is before the headline.

## The 4.2 bar, defined so it cannot be gamed

Weighted score with Sven's weights (I 25, D 15, F 15, N 10, R 15, L 10, A 10) must be >= 4.2 for the
day's headline contribution AND no dimension below 3.5 AND originality must be earned by a named
novel mechanism (new lemma/definition/counterexample), not by renaming classical work. A day with no
4.2 row says so plainly and names the flip lemma that would create one. Registry count, row count,
and merge count earn zero. Mechanism >> rows (M18 ruling).

## Reply rubric — self-check every reply before sending

Shape for substantive replies (~120-220 words, 4x not 20x):
1. Verdict first, whose result it is, exact label (PURE / CLAIM / written / computational / conditional).
2. Evidence: exact numbers, PR/commit, CI state at exact head, axioms. No number without a source.
3. Residual: what is still open, in one clause. Clone inherits plan, never status.
4. Next flip: the one lemma/step that changes the outcome, or the one decision that is Sven's.
Terse/playful Sven messages get terse/playful replies; steering questions get the full shape.
One question at a time, only when genuinely blocked. Lead with the real opinion, even against Sven.
Self-correct on the record the same turn a figure is found wrong.

Dimension checks: Impact — does it move a frontier or only a row? Depth — mechanism or bookkeeping?
Formalization — Lean exit 0 + standard axioms, or labeled otherwise? Novelty — new mechanism named?
Rigor — exact-head CI, statement byte-match, censored cases explicit? Leverage — does the next theorem
get cheaper? Adoption — would Bo/Tao/a referee take it as-is, attribution honest?

## Work discipline fixes (from tonight's failures)

- Build before PR: no draft PR for Lean that has not built locally at that head; CI-disabled forks
  get local build evidence in the PR body or the PR does not open.
- Merge only exact-head green + mergeable; stacked PRs landed to main explicitly, label preserved.
- Watch alerts: owner first ("Gomez-Motwani upstream, not ours"), claim/verified label in headline.
- Figures: replay before reporting; percent claims carry numerator/denominator.
- Memory: read current MEMORY.md before citing; background rewrites it; preferences (4x, Bridge
  Daddy, park k12, Palomar deprioritized) applied without re-asking.
- Proactive synthesis: rank by leverage daily, kill list explicit, no routine roundups.

## Daily matrix

`matrix.csv` one row per contribution per day: date, contribution, owner, status, I,D,F,N,R,L,A,
evidence (PR/commit/CI), novel_mechanism, residual, next_flip. `validate_matrix.py` enforces:
weights sum, score recomputation, 4.2 claim only if supported, evidence required for F>=4 and R>=4,
novel_mechanism required for N>=4, owner required, no status stronger than evidence label.

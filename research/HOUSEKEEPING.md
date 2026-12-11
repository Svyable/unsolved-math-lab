# Repo housekeeping + full matrix clean run

Sven, Dec 11 2026. Goal: merge everything certified, nip dead branches,
never lose drafted research, run full variant matrix cleanly.

## Rules
1. Merge: green + mergeable + certified, own repos, tap rule. Draft = not merge.
2. Delete branch only if merged, or closed/superseded AND archive tag created first:
   `archive/<problem>-<branch>-<date>` at exact head SHA. Record SHA in PR/ledger.
3. Never delete base branch of open PR. Never delete draft research without tag.
4. Branch naming: `research/<problem>-<slug>`, `palomar/<problem>-<variant>`,
   `fix/<problem>-<slug>`. One PR per branch, PR body = record, no issues.
5. Draft PR ledger: every draft lists proved / killed / residual exact lemma,
   CI status, next flip. Stale >14d: rebase, archive-tag, or close with successor link.
6. CI gates: build + sorry audit + axiom audit on exact head; docs timeout != math fail,
   label separately, do not merge on unstable.
7. Matrix generation: script reads Palomar feed + fc formal_proof links + repo PR/CI state,
   emits VARIANT-MATRIX.md rows; human edits only verdict/next-flip columns.
   Clean run: fresh feed pull, diff vs last matrix, flag new locks same day.

## 1115 / 820 sweep Dec 11 2026
- Palomar today: 68 entries, no 1115 lock, no 820 lock. 514(ii) PALOMAR-2026-12-11-000027.
- erdos-1115: main 02841ab8 CI success. PRs #1,#3,#4,#5,#6 merged, #2 closed conflicting.
  Branch palomar-setup 4980354f43e65ce67169ca5e678eec2aecb8827a archived tag
  archive/1115-palomar-setup-2026-12-11, then deleted. Recovery: checkout tag.
  Remaining: main only. Authorization/provenance blocker unchanged, not a branch problem.
- erdos-820: main 48920a90 CI success, PR #1 merged, no other branches.
  Remaining: main only. Mira two_pow_upper PALOMAR-2026-12-08-000072;
  analytic core + Prachar input open, conditional reductions labeled.

## Matrix rows refresh
| Problem | Palomar | Svyable state | Next flip |
|---|---|---|---|
| 1115 | none today | main certified package, authorization blocked | Boris Alexeev authorization/provenance |
| 820 | Mira 000072 two_pow_upper | main reductions merged CI green | analytic core explicit-formula / Prachar input |
| 514(ii) | 000027 Dec 11 | length_variant registered | Bloom reply, fc link |

## Clean matrix run instructions
1. Pull Palomar feed, list today locks, diff problem numbers vs matrix.
2. For each row: fc statement link? Palomar ID? repo main SHA + CI? open draft PRs?
3. Merge green certified, archive-tag dead branches, update ledger.
4. Publish matrix PR draft, merge only when CI green and rows verified live.

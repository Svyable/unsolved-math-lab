# Stack-codes matrix — two-way scan Tao bounds ↔ Palomar/fc (+ prize layer)

Date: 11 Dec 2026. Script: `build_matrix.py` (live fetch Tao constants, Palomar API all entries, fc sparse clone, Erdős prize yaml). Outputs `matrix.csv/json`, `prizes.csv`, `daily_diff.py`.

## Coverage (exact counts)

| Direction | Count | % |
|---|---:|---:|
| Tao constants | 139 | — |
| Tao with Erdős # in prose | 11 | 7.9% |
| Tao exact Palomar ID in prose | 16 | 11.5% |
| Tao matched via Erdős number only | 2 | 1.4% |
| Tao Erdős-only, no Palomar entry | 5 | 3.6% |
| Tao unmatched either side | 116 | 83.5% |
| Palomar registry total | 2,559 | — |
| Palomar matched to a Tao constant | 27 | 1.1% |
| Palomar locks today 2026-12-11 | 68 | — |
| Today matched to Tao | 1 (C1b minimum overlap, PALOMAR-2026-12-11-000062) | 1.5% |
| fc Erdős files | 1,038 | — |
| fc files with formal_proof | 644 | 62% |
| fc OptimizationConstants files | 5 (1a, 6a, 7a, 7b, 14) | 3.6% of Tao |

Join exists in prose, not schema — both directions. Tao→Palomar exact-ID is strongest key (16); Erdős number adds only 2. Reverse: 98.9% of Palomar has no Tao constant; today 67/68 locks unmatched (theorems, not bounds).

## Exemplar rows

- **C5a Sidon = Erdős 30**, exact PALOMAR-2026-12-05-000029, codes 11B34/11B83/math.NT, prize Erdős $1,000, bound 2√2/3. Full stack.
- **C1b minimum overlap = Erdős 36**, exact 3 IDs + today 000062 via number, codes 11B30/11B75/42A05. Only today lock hitting Tao.
- **C51a maximum-term = Erdős 513**, exact 000047, codes 30D15/30D20/math.CV — same stack as 514 entries.
- **C4c Behrend = Erdős 142**, $10,000 prize, Erdős-only no Palomar — prize without lock.
- **C17a diagonal Ramsey = Erdős 77**, $250, no Palomar. **C101a Gyárfás 617** matched via number only.

## Prize layer

Matrix columns `prize_erdos / prize_source / prize_conjectures_io`; ledger `prizes.csv`:
Collatz Bakuage ¥120M (MathSciNet journal + 2yr + host discretion); Clay $1M×6 unsolved (qualifying outlet + 2yr + acceptance, no direct submission); Beal $1M AMS trust (refereed proof/counterexample, no direct submission); Erdős 114 prizes $59,733 face, open ~50/$31,120, Combinatorics Foundation peer-reviewed + community acceptance; conjectures.io dynamic 2.5%→12.5% Alpha treasury/15d locked at submission, 0.5 TAO fee, chat logs required, first valid proof, defect award min($750, bounty).
Tao rows carrying Erdős prize: C4c $10,000, C5a $1,000, C17a/C17b/C84b $250. Prize ≠ lock: highest prize row has no Palomar entry.

## Gaps

No MSC/arXiv/Erdős/Palomar/fc fields in Tao template; codes only recoverable via Palomar join (18/139 rows get codes). Author/agent structured only via Palomar authors; Tao AI disclosure prose-only. Verification asterisk binary vs Palomar trust. fc OptimizationConstants 5 files vs 139 constants — statement layer thinnest.

## Daily diff

Hardened in `daily_diff.py` + `README.md`: Palomar feed + Tao Recent progress + fc formal_proof (local sparse checkout, no clone/API in script) diffed vs `matrix.csv`/state — new/matched/unmatched locks, prize changes, code stacks, Markdown+JSON. Offline tests in `tests/`; GitHub Actions workflow is manual `workflow_dispatch` only (no schedule without Sven approval). Human edits verdict/next-flip only.

# Unmatched 116 Tao constants — classification

Date: 11 Dec 2026. Exact labels: written classification + exact counts.
No theorem claimed. Stack codes are **assigned** (arXiv primary;secondary ×
MSC2020 primary), not recovered from Tao schema. Candidate scan: Tao prose,
fc sparse clone (`ErdosProblems` + `OptimizationConstants`, 5 files), Palomar
title/theorem-name scan over 2,562 entries refetched 11 Dec 2026 (matrix
snapshot had 2,559). `exact` = fc OptimizationConstants file for that
constant, or Palomar/fc candidate statement-audited exact in
PROSE-AUDIT-7.md + PROSE-AUDIT-40.md (11 Dec 2026); `prose` = candidate
plausibly on-target but statement equivalence **not** verified (ID not
recorded, or extraction lemma missing); `none` = no candidate found by
that scan, incl. audited false friends / killed adjacent statements. Full rows:
`classification-116.csv` (generator `classify_unmatched.py`, asserts 116).

## Counts

| Axis | Counts |
|---|---|
| Candidate | exact 19 (C6a, C7a, C14a fc; 16 audited in PROSE-AUDIT-7/40) · prose 7 · none 90 |
| Tier (leverage) | A 15 · B 49 · C 47 · D 5 |
| arXiv primary | math.CO 24 · math.NT 24 · math.MG 14 · math.CA 11 · math.PR 10 · math.CV 7 · math.FA 6 · cs.CC 6 · cs.DS 3 · math.GT 3 · math.AG 2 · math.LO/math.OC/math.AP/cs.IT/math.GR/quant-ph 1 each |
| Prize | `prize_erdos` blank for all 116 in matrix; only candidate prize is C90a via Erdős 2 ($1,000, yaml status disproved) |
| Matrix flags | Lean mention 55/116 · cert SHA present 30/116 |

Headline after PROSE-AUDIT-40 (remaining 40 audited 11 Dec 2026):
19/116 (16%) have an exact statement/bound lock, 7 prose-unresolved
(6 missing candidate ID, C20b extraction lemma), 90 none. The join gap is
now mostly **absence of formalization**, not audit debt: 22 of the 40
prose candidates were adjacent false friends (wrong direction, wrong
object, restricted class, or conditional/aspect mismatch).
Audit of the 7 strongest prose candidates (PROSE-AUDIT-7.md, 11 Dec 2026):
C11a EXACT-VALUE `√(π/2)`, C85a EXACT-BOUND `≤3`, C20c EXACT-BOUND
`≥√(2π)` (one-way inclusion caveat), C49a EXACT-IMPLICATION weak
`≤2−1/144`, C75a EXACT-BOUND `≤3/2−2.05522e-30`, C6a EXACT-BOUND `≥0.38234`,
C10c **KILLED** (Spencer subsets only, no implication for general matrices).
Ramsey C17a bracket extraction (limsup `≤4e^{−δ}` from
PALOMAR-2026-12-11-000041, √2 lower conditional on Erdős input) is in
PROSE-AUDIT-7.md + `ramsey-bracket/RamseyBracket.lean`.
False-friend warnings: fc Erdős 504 is minimax angle, **not** Sendov C69a;
fc Erdős 742 (diameter-critical) is only adjacent to Caccetta–Häggkvist C96a;
C15a title is bare "15a" in the snapshot — definition pin before any work.

## Tier definitions (one lemma flips outcome)

- **A (15):** certificate / finite / classical-bound formalization or a
  statement-equivalence audit flips lock status. Top queue by rank:
  C10c, C1c, C1d, C85a, C90a, C93a, C97a, C14a, C49a, C53a, C11a, C23a,
  C6a, C75a, C29a.
- **B (49):** statement-layer or known-theorem formalization, substantial
  infra (e.g. C27a via fc 508, C28a via fc 505, C89a/b/d flag algebras,
  C63a/C64a exponent extraction from PALOMAR-2026-12-05-000072).
- **C (47):** deep open bound research (cap set C4a, PFR C18a, KLS-adjacent
  C20a/b, Falconer C34a, prime gaps C88a/b).
- **D (5):** foundational/millennium-scale or definition open: C15a, C56a,
  C61a, C62a, C66a.

Rank in CSV: tier, then cert SHA present, Lean mention, AI mention — a
leverage proxy, not a difficulty proof. Each row names its flip lemma.

## Residual queue

1. Record candidate IDs for 6 prose-unresolved rows (C23a, C100a, C44a,
   C55a, C69a, C62a) and audit; C20b Poincaré⇒isotropic extraction lemma.
   See PROSE-AUDIT-40.md.
2. fc OptimizationConstants statements for tier-A `none` rows (C93a, C97a)
   then certificate formalization.
3. Pin C15a definition; re-scan Palomar daily (registry 2,568 at PROSE-AUDIT-40 fetch; Ramsey lock PALOMAR-2026-12-11-000041, see BEHREND-RAMSEY.md).

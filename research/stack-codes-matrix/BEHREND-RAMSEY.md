# Prize-without-lock deep dive: C4c Behrend (Erdős 142) + C17a Ramsey (Erdős 77)

Date: 11 Dec 2026. Exact labels: fc statements quoted from sparse clone
`/tmp/fc`; Tao bounds from `/tmp/optprob/constants/{4c,17a}.md`; Palomar scan
2,562 entries refetched 11 Dec 2026. No theorem claimed, no submission.

## C4c Behrend — Erdős 142, $10,000, still no Palomar lock

Stack: math.CO;math.NT × 11B30 (assigned). Tao constant:
`C4c = limsup log2(N/r3(N))/sqrt(log2 N)`, r3 = largest 3-AP-free subset of
{1..N}. Best Tao upper bound asterisked 2.5856858564 (Kaw2026, exact rational
certificate, Lean core conditional on ER2026 measure/Green–Wolf steps in
prose); certified-row bound 2.60685 (ER2026 preprint); lower bound 0 trivial
— no positive lower bound known, C4c > 0 is itself open.

**Exact fc statement (142.lean):** main `erdos_142 (k : ℕ) :
(fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k` with
`r := Set.IsAPOfLengthFree.maxCard`, answer `sorry`; variants
`erdos_142.variants.lower` (r_k = o(N/log N), k>1), `.isTheta`,
`.three` (asymptotic formula for r3). **None of these is the Behrend
constant.** The fc layer asks for an asymptotic formula; C4c is a limsup
exponent constant for a construction lower bound on r3. Statement mismatch
is the first gap, before any proof gap.

**Formalization scan:** no Palomar entry with theorem `Erdos142.*` or
Behrend title (2,562 scanned). Tao prose lists three Lean efforts, all
asterisked/unrefereed: 555tery `erdos142_cairn_target` (2.665303, Cairn
C-58), Van Horn `BehrendOptimal` two-band optimum (2.650989), LaV2026/
Kaw2026 discrete cores (25 Lean theorems each, measure steps prose,
conditional on ER2026).

**Missing lemma (the flip):** end-to-end digit-sphere construction —
points on a sphere in {0..d-1}^n are 3-AP-free, base-(2d) embedding
preserves this, counting gives r3(N) ≥ N·2^{-(2√2+o(1))√(log2 N)} — plus
the bridge `r 3 N = Set.IsAPOfLengthFree.maxCard 3 N` to fc's `r`.
That flips C4c from no-lock to a classical-bound lock at 2√2; beating
2.60685 needs the ER2026 tower, a research formalization.

**Feasibility verdict: B — feasible classical formalization, not a prize
route.** $10,000 attaches to Erdős 142 (asymptotic formula), not to a
Behrend bound. Under the publication gate this is internal research /
named-variant only with Sven's explicit authorization; do not represent
as solving 142. Novelty risk: three competing Lean cores already exist
in Tao prose — audit/replay may beat rebuilding.

## C17a Ramsey — Erdős 77, $250, bound now locked, constant open

Stack: math.CO × 05D10;05C55 (Palomar classification of the lock below).
Tao: C17 = lim R(k)^{1/k} if it exists; bounds read as limsup/liminf.
Certified upper 4e^{-0.14/e} ≈ 3.7992027396 (GNNW2024); asterisked
3.792/3.7708 claims disputed/unrefereed on the Tao page (Lemma 14 v1
failure documented there). Lower √2 (Erdős 1947).

**Exact fc statement (77.lean):** `erdos_77 : Filter.Tendsto
(fun k : ℕ ↦ (SimpleGraph.diagonalRamsey k : ℝ) ^ (1 / (k : ℝ)))
Filter.atTop (𝓝 erdos_77.answer)`, answer `sorry`, AMS 5, research open.
Existence of the limit is part of the statement — strictly stronger than
any bound on limsup.

**Formalization scan — verdict changed during this task:** no `Erdos77.*`
Palomar entry, but **PALOMAR-2026-12-11-000041** "Upper bounds for
multicolour Ramsey numbers" (Gabriel Dahia, trust qualified, registered
2026-12-11) formalizes Balister–Bollobás–Campos–Griffiths–Hurley–Morris–
Sahasrabudhe–Tiba: `SimpleGraph.ramseyNumber_le_exp_mul_pow'` and
`exists_eventually_ramseyNumber_fin_two_le_exp_mul_pow'` — ∃δ>0,
R(k,k) ≤ exp(-δk)·4^k eventually. So "prize without lock" is now stale
for the bound layer: the exponential improvement over 4 is locked; the
fc 77 limit/value and the $250 prize target are not.

**Missing lemma (the flip):** extraction, not new Ramsey theory —
limsup R(k)^{1/k} ≤ 4e^{-δ} from 000041's eventual bound, paired with
Erdős √2 lower bound formalization, giving a two-sided C17a bracket
statement in fc OptimizationConstants shape. Exact constant / limit
existence has no known flip lemma.

**Feasibility verdict: A for the bracket extraction, D for fc 77.**
Cheapest high-leverage move in this pair: statement-pin C17a limsup/
liminf in fc form + derive the 4e^{-δ} corollary from the locked
theorem (needs source access to gdahia/MulticolourRamsey at commit
4b27456a; audit statement equivalence first). Do not claim Erdős 77.

## Residual queue

1. Ramsey bracket extraction audit (000041 statement vs Tao C17a) — A.
2. Behrend: replay/audit existing Lean cores before any rebuild; pin
   C4c limsup statement (fc has no such statement) — B.
3. Both: prize ≠ lock ≠ constant; keep labels separate in matrix.

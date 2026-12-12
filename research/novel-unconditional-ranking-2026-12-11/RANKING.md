# Novel unconditional Erdős resolution — scout/rank, 2026-12-11

Criterion: novel mechanism × full statement (or authorized variant) ×
flip-lemma leverage × Lean feasibility. Excluded from attack scope this run:
Sidon #30, #460, #517 (own lanes). Gate: only a full unconditional Lean proof
(exit 0, standard axioms, zero reachable sorry, premises discharged in the
same closure) is a resolution. Reductions/conditionals are labelled internal
research, never dressed as solves. No Palomar/upstream/external actions.

Labels: [LEAN] exit-0 + standard axioms · [WRITTEN] · [LEAD] unrefereed claim
by others · [OPEN] missing lemma.

## Verdict in one line

No portfolio target outside #30/#460/#517 is one feasible lemma from a novel
unconditional resolution. The highest-leverage *novel* target is **1168 in
ZFC** (flip = e→c lift, not session-feasible); the highest-leverage
*attackable* flip was **1148's exact residual**, now proved in Lean
(erdos-1148 PR #2): the main `≤ n` statement is equivalent to its
`r = n - ⌊√n⌋² ≡ 2 (mod 4)` class, where any representation must drop below
`⌊√n⌋` in both positive slots. 881 and 1148-main are closed by others —
novelty there is dead; do not re-cook.

## Ranked table (leverage = novelty × closeness ÷ formalization mass, /10)

| # | Target | Novel? | Full stmt / variant | Flip lemma | Lev. | Lean feas. |
|---|---|---|---|---|---|---|
| 1 | **1168 ZFC** `¬CardinalCountableColorRamsey (ℵ_{ω+1})` | Yes — open since EHR65; GCH case classical [LEAN] | Full fc statement, research open | e→c lift: cofinality colouring e on θ=ℵ_{ω+1} ⇒ pair colouring c, χ exactly κ, eliminating every use of `2^{ℵ_ω}=ℵ_{ω+1}` | **5.0** | Low: lift is paper-only, no χ statement in Lean yet; possible □/◇-strength obstruction |
| 2 | **855 unconditional** π(x+y)≤π(x)+π(y), y≤x | Yes if true; possibly false (Hensley–Richards admissible 447-tuple, width 3159, suggests eventual fixed-y violation at astronomical x) | Full fc statement | Strip lemma: V(x,y)≤M(x,y) for y<√x·log²x, unconditionally (outside strip: RH variants [LEAN]) | **3.5** | Very low: beyond current unconditional technology; rate-c computation still unfinished (c not computed) |
| 3 | **820 c_H ≥ log φ** | Assembly only: Fan–Pollack (Dirichlet GRH) + transfer/absorption [LEAN]; mathematics classical-conditional + import | Authorized variant (lower half of log-log exponent) | Analytic core: π(x;d,1)≫x/(φ(d)log x), d≤x^{1/2}/(log x)³, via Perron + zero counting + zero-sum | **3.0** | Low: multi-thousand lines; shared core with 770/985/695/462 — infrastructure value, not novel mechanism |
| 4 | **985 ĝ(p)<√p−2, p>2791** | Assembly only: McGown–Treviño–Trudgian under GRH + verified-GRH import | Sharp variant; main fc statement weaker | Bach Lemma 1 (smoothed Chebyshev, character sums) + sieve inequality + 68,030-prime exceptional check, in one closure | **2.5** | Low-medium: farm closing sorries (PR #6, 17→13); mass is the issue, not one lemma |
| 5 | **Collatz substitution residual** | Yes — full conjecture | Full statement | Uniform termination of iterated meeting recursion / one genuinely new rank-paid edge crossing the old separating cut, for every survivor (unbounded depth, no uniform clock) | **2.0** | ~0 this horizon: finite templates near τ retired; seam-49 PRs are rows, not mechanism |
| 6 | **1148 main ≤n** | **No** — settled by Chojecki (2026) via Duke/ELMV [LEAD→published preprint]; Lean formalisation by plby; continued-fraction proof also claimed by others | Full fc statement, research solved | Residual class r≡2 (mod 4) with x,y<⌊√n⌋ — **reduction now [LEAN], PR #2**; closing it elementarily would be a new proof of a solved problem, Duke-depth | 1.5 novel / **8 attackable** | Reduction: done. Full: very low |
| 7 | **881** | **No** — Yan (arXiv:2612.11282, 7 Dec 2026) [LEAD]: negative answer every k≥3; Guillabert–Camelo k=17 [LEAN, others]; Lee k=2 positive | Full statement closed modulo Yan audit | None: k=12 lane's premise (3≤k≤12 open) is gone if Yan holds | **0** | Parked correctly; only residual value is auditing Yan, formalization-only |

New claims checked this run: Yan 881 (above) and Chojecki 1148 (above) are
the two lane-closing claims; both are others' results, labelled [LEAD] until
audited, and neither creates a novel target for us. No other new claim in the
portfolio changed a ranking.

## Attack executed: 1148 flip lemma (top attackable, non-#30/#460/#517)

`Svyable/erdos-1148` PR #2, `MainReduction.lean` [LEAN: local exit 0,
axioms `[propext, Classical.choice, Quot.sound]` ×3, zero sorry; CI verdict
in PR]. Weaker all-n variant (`≤ n+2√n`, own proof, merged, CI green)
untouched. Theorems:

- `boundedRep_of_mod_ne_two`: r%4≠2 ⇒ bounded rep, explicit
  (r odd: (u,k+1,k); r=4j+4: (u,j+2,j); r=0: (u,0,0), u=⌊√n⌋).
- `sqrt_lt_of_mod_two`: r%4=2 ⇒ any bounded rep has x,y<u
  (difference of squares ≢2 mod 4). Elementary argument stops exactly here.
- `main_iff_residual`: main statement ⇔ restriction to r%4=2.

Clone inherits plan, never status: this does not prove 1148 main, and no
submission shape exists for it. Its value is exactness — any future
elementary attack must produce reps with x,y<u in the r≡2 class, i.e. beat
the parity wall, which is precisely where Duke equidistribution enters.

## Next flip, in order

1. **1168**: state the e→c lift with exact quantifiers in Lean and audit
   every cardinal-arithmetic consumption; kill condition = consistency of
   the positive relation or □/◇-strength necessity (either is a result,
   labelled honestly).
2. **855**: finish rate-c (sieve never completed; c uncomputed) before any
   Lean — cheap falsification of the strip route.
3. **820/985**: shared explicit-formula core only if Sven wants
   infrastructure over novelty; label assembly, not mechanism.
4. **881/1148**: closed by others; audit-only, no burner.

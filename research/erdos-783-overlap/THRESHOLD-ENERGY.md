# Weighted threshold energy, by peeling

Parent #141 at 05502404a002a49c85d649883639327c628bd86d. Uses its existing separated, harmonic, actual multiplicity and floor compensation definitions. This is a different proof route from the written canonical-pivot argument in SharpRepair.md.

## Written theorem
For arbitrary nonnegative weights w, product-threshold conflict graph on a finite A admits a separated B with (sum_{a in A minus B} w(a))^2 <= sum_{a != b, ab<=N} w(a)w(b) (ordered energy). If min(A)*max(A)>N, the maximum is isolated: retain it and recurse. Otherwise the minimum is dominating: recurse on the remaining vertices with mass M and deletion cost c; either retain the minimum alone or delete it and use the recursive repair. The exact increment in ordered energy is 2*w(min)*M and the parent's scalar threshold_vertex_step proves min(M,w(min)+c)^2<=c^2+2*w(min)*M. This proves the geometry by induction, with no reciprocal or coprimality premise.

For reciprocals and actual pairwise coprime positive denominators, orderedHits counts distinct ordered pairs dividing each m in [1,N], exactly sum r_m(r_m-1). Each conflicting ordered edge with ab<=N costs (N+1)/(ab)<=2 floor(N/(ab)) by the parent's compensated bound at the empty remainder. Thus if r_m<=R, the repair satisfies (N+1)*mu(A minus B)^2 <= 2R*sum(r_m-1)_+. In particular coefficient FOUR holds whenever no mark has three distinct divisors from A, WITHOUT any small reciprocal mass cap. A={2,3,5},N=25 has small reciprocal mass 31/30>1 and no triple intersection. N=30 is a genuine perturbation breaking that premise. The full #141 coefficient-four result with arbitrary overlap degree under the small-mass budget is still owed. The new geometry is a bridge toward it, not the entire result.

## Hypothesis ledger
- Weighted threshold geometry: min/max product dichotomy; no mass budget, no coprimality.
- Actual incidence: pairwise coprimality, positive denominators, strict diagonal exclusion.
- Degree cap: explicit on every mark, not an average. Required for the budget-free coefficient-four theorem.
- Full general floor compensation and triple charging at arbitrary overlap degree: not crossed.
- General graph falsifier: disjoint matching of three unit-weight edges forces deletion weight three, ordered energy six; nine > six. Threshold property cannot be omitted.

Independent integer/BigInt replay {"weighted":62976,"arith":4264,"tripleFree":3461,"overBudget":427}. Parent theorem and local receipt are donors only; new code awaits exact-head verification. No local Lean binary. No novelty priority or external submission, no merge.

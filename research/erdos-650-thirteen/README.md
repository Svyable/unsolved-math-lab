# Erdős 650: exhaustive real-linear obstruction through thirteen

**COMPUTATIONAL / written reduction**, not yet a kernel-certified theorem. AI-assisted. This independently extends the length-3N variant in [PR #102](https://github.com/Svyable/unsolved-math-lab/pull/102), pinned head 6ace945291c198a2ef076b4c4a8688ce281bc4f1. The exact real-linear relaxation has no model in all 21 minimal-deficiency profiles for 10 <= s <= 13 (local Z3 4.13.3.0). There are no profiles below ten. Thus the mathematical transport, if accepted together with correct SMT UNSAT answers, yields f3(m)=m for all m<=13. This is a computer-assisted result candidate, not an unconditional Lean certification or a priority claim.

## Exact target, literature and duplicate scope
Use the same strict interval and real x>=1 as PR #102, and Good/f3 at [formal-conjectures #39](https://github.com/Svyable/formal-conjectures/pull/39), 493c3e827a32acf1d48e3c0b4da81e5c98a88cff. See van Doorn, Li and Tang, arXiv:2603.28636 (https://arxiv.org/abs/2603.28636), the original length-2N formula and longer-interval direction. No historical priority or Palomar duplicate exclusion has been established for the thirteen threshold. No registry action.

## Definition-first: reduce every Hall failure to a finite ordered system
If a Hall-deficient set exists, select an inclusion-minimal one S. Write s=|S| and G for its distinct neighbors. Then |G|<s, while deleting any one modulus gives a set with at least s-1 neighbors by minimality, contained in G. Thus |G|=s-1, exactly. Each positive modulus <=N has a multiple inside the open interval; N>0 for nonempty S. Empty and singleton cases are harmless.

Normalize positions by y=(b-x)/N. This **does not** preserve divisibility, and we do not assume that it does. It preserves ordering, differences and arithmetic progression membership. Let the sorted s-1 neighbors lie in (0,1], (1,2], (2,3), with counts l,m,r. The consecutive-multiple pair crossing the first cut exists inside the interval for every modulus. Its positive difference d=a/N is <=1. The first-cut pair recovers a, so the s selected pairs are distinct and their d values are pairwise distinct. The analogous second-cut pair exists except possibly when a=N, its left endpoint is at y=2, and its right endpoint is excluded at y=3. Therefore s<=l*m and s<=m*r+1. If r=0, the latter gives s<=1, impossible for a deficient S; l,m are positive. These inequalities together with l+m+r=s-1 enumerate all profiles. Counts for s=10,11,12,13 are 1,3,7,10.

For a selected first pair (u,v), d=v-u. Every y=u+k*d in (0,3) must be one of the sorted points of G, because the original integer is a multiple of the same a. Enforce this only for k=-1,2,3; dropping other multiples is a relaxation, not an assumption of completeness. Each selected difference must also occur in a middle-right pair or be the sole possible endpoint-loss case (d=1 and the largest middle point is 2). This condition is deliberately weaker than requiring an actual second-cut choice with divisibility; every true counterexample satisfies it.

The generator uses only rational linear real arithmetic, Boolean choices, strict inequalities, and equalities. No numerical discretization, no bounded x or N, no prime-density argument. SAT would only give a relaxed model and need arithmetic realization; UNSAT rules out all actual witnesses satisfying the transport. The formula uses **at least** s selected first pairs, so it includes the exactly-s counterexample. Minimal Hall deficiency then excludes every failed subset of A when |A|<=13. Hall's theorem supplies the full matching. The upper bound f3(m)<=m follows from injectivity.

## Local exploratory results and controls
Z3 4.13.3.0 returned UNSAT for all 21 required profiles, including all 10 at s=13. Exploratory s=14 runs eliminated some profiles but others timed out; no fourteen claim. Dropping progression closure makes (2,5,2), (2,6,2), (3,4,3) SAT; these are relaxation models only. Strict endpoint control: a=N, x a multiple of N gives normalized points 1 and 2, not 0 or 3. A second solver implementation or independent proof checker has NOT yet checked the solver proofs. SMT UNSAT does not become a Lean proof merely by recording it. Do not use native_decide or untrusted axioms to promote the result.

## Reproduce
```sh
python3 research/erdos-650-thirteen/solve.py --max 13 --output /tmp/650-lra
python3 -O research/erdos-650-thirteen/solve.py --max 13
# Optional raw proof objects (can be large; not independent certificates):
python3 research/erdos-650-thirteen/solve.py --max 13 --output /tmp/650-proofs --proof
```
CI uses the distro's Z3, prints version and formula SHA-256, fails on SAT or unknown, and uploads the actual formulas and solver responses. Local exploratory checks used the libz3 C API; committed generator and controls await exact-head CI. A proof-generating replay is separate.

## Bridge ledger and next flip
Crossed in writing: minimal Hall deficiency -> finite exact profiles; true integer-divisibility counterexample -> real-linear necessary constraints. Crossed computationally: UNSAT all 21 systems. Not crossed: independent checked certificates of UNSAT and exact Mathlib Hall/normalization transport. Clone the saturation plan, never its proof status. Next: replace the solver trust boundary with a checked rational Farkas/DPLL certificate or a direct Lean proof; add both right and left progression choices, symmetry reductions and incremental solver pruning for unresolved s=14 profiles. No merge until exact-head gate and scope review.

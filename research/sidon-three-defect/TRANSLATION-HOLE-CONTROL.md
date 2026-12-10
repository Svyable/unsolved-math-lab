# Macroscopic replacement can preserve short differences, even with insertions at both ends

## Statement and purpose

Let D be a perfect cyclic difference set of size m≥18 on the circle of circumference v=m²−m+1, read as integers in [0,v−1]. For any integer 1≤h≤(v−1)/2, there is a nonzero translate B of D such that:

* B loses exactly m−1 of the original marks.
* Each of the two end strips of width 8m contains at least one new mark.
* The total number of missing positive integer differences at most h is at most h(h+1)/v.

Thus for any sequence h=o(m^{3/2}), the same replacement for that h has o(m) holes simultaneously throughout the entire prefix. This is a counterexample to inferring Ω(m) short holes from macroscopic replacement, even with insertions at both ends. It is not a counterexample to the actual inverse-saturation conjecture: the required endpoint masses are of order √m in narrower-than-m^{3/2} strips, not just nonempty strips. The construction stays in the same modulus and does not raise the cardinality.

## Proof

Choose a uniform translation t mod v. Its circular difference set remains perfect; its integer readout B_t is Sidon, since a repeated positive integer difference would repeat a nonzero modular difference. When t≠0, the overlap |D ∩ B_t| is exactly one, by the same unique difference property.

Write w=8m. The strips [0,w−1] and [v−w,v−1] are disjoint. For either strip let X count B_t's marks in it. Each position is occupied for m of the v translations. Each ordered pair of distinct positions occurs together for exactly one translation, because the difference between them is represented uniquely in D. Consequently μ=E[X]=mw/v≥8 and E[X(X−1)]=w(w−1)/v. Expanding gives Var(X)=μ(1−w/v), since v=m²−m+1. By Chebyshev,

    Pr(X≤1) ≤ Var(X)/(μ−1)² ≤ 8/49,

the last bound following since μ/(μ−1)² is decreasing for μ>1. By a union bound at least 33v/49 translations put at least two marks in each strip. Exclude t=0 and retain more than v/2 translations (v≥307). With only one common mark in the entire readout, each strip then contains a new mark.

For each d≤h the unique oriented modular pair for d reads out as positive integer difference d unless its arc of length d crosses the cut. This occurs for exactly d of the v translations, counting the appropriate half-open arc including the destination. Hence the sum of hole counts over **all** translations is exactly h(h+1)/2. Averaging over the eligible translations gives one with at most h(h+1)/v holes. Every shorter prefix is bounded by the same hole count, proving the simultaneous conclusion without selecting a separate cut for each scale.

The occupancy argument is also a template: for any width w with w/m→∞ and 2w≤v, the same calculation and Chebyshev imply that a proportion 1−o(1) of translations have both occupancies (1+o(1))mw/v. Removing identity costs one translation. The averaging constant improves to (1/2+o(1)) in front of h(h+1)/v. At w=o(m^{3/2}) this occupancy is still o(√m), which locates precisely what the inverse-saturation hypotheses must add.

## Replay and next task

`node research/sidon-three-defect/translation-hole-control.mjs` constructs exact perfect cores using projective orbits over twelve prime fields; it checks 6,652 translations, 31 widths and 28 joint hole-and-endpoint certificates. The finite replay was executed in JavaScript; the probability/counting proof is written, not Lean-certified. This strengthens the earlier unconditioned translation control by forcing new marks in both microscopic end strips and a single uniform prefix guarantee. No better Erdős #30 bound or historical novelty claim.

**Next task:** use surplus occupancy above the expected mw/v, not insertion alone, in a short-hole lower bound. The precise test regime is endpoint counts ∼√(m/2) at width o(m^{3/2}) together with nearly full size. This control requires any genuine rigidity reduction to distinguish that regime from a typical cyclic translate, even after macroscopic replacement.

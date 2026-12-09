# A single concentration argument from dimension 18

This extends the exact concentration checker for the **real upper** [Kovalev inequality (6.6)](https://arxiv.org/html/2607.17373v1#S6) from dimension 21 down to dimension 18. The upper inequality was already covered in these three dimensions by the older pinned-envelope certificate. This change simplifies the proof; it does not prove a new dimension, address the lower inequality, or constitute a full Lean replay.

The specification and analytic proof are in [UNIFIED-CONCENTRATION.md](UNIFIED-CONCENTRATION.md) and [ALL-DIMENSIONS.md](ALL-DIMENSIONS.md). The gap in carrying over that proof was a strict enclosure on the small-dimensional strip, not the SVD or the form of the Gaussian comparison.

* Use the exact even-dimensional normalization as well as the odd one. The chi radius satisfies E R₂ = √(π/2) and E R₍ⱼ₊₂₎ / E Rⱼ = (j+1)/j. Hence for even n the fourth power of the factor is n(n+2)π²/(4n⁴) times the fourth power of the product of (j+1)/j over even j from 2 to n−2. Round π upward using 355/113 here; the odd-dimensional formula has π in the denominator and uses 333/106.
* The maximum tail weight C is also bounded by the top share m. Thus C/L ≤ m/[(1−m)q], for 0<m<1 and q>0. In a box use the upper m and lower q; take the minimum with the original cap. Where a denominator can vanish ignore this bound. For the pure spike, all tail weights vanish and the original convention applies.
* The chosen nonnegative probes need not have sum at most one; see [the finite dual lemma](DIRECT-DUAL-LEAN.md). The additional local floating search merely picks probes. The checker encloses the resulting exact rational probe at both endpoints and certifies its lower half-moment enclosure is positive before raising it to the fourth power.
* For n=18, use the moment-refined variance certificate with top share ≤51/200, rather than 1/4. The same proof and necessary domain inequality apply with this rational threshold. Its box certificate already works at n=16, and monotonicity in 1/n extends it to n=18. The directed concentration boxes start at floor((51/200)B)/B, so there is no gap. At n=19,20 use the original stable-rank-four bound below 1/4.

Run from the repository root:

    node research/hardy-matrix-upper/stable-rank-51-over-200.mjs
    node research/hardy-matrix-upper/concentration-dimensions-18-20.mjs

The stable-rank checker accepts 112 boxes and prunes 84 at maximum depth 9. The concentration checker accepted 1412, 852, and 560 boxes in dimensions 18, 19, and 20 respectively, with zero unresolved boxes. It retains the strict factor 5001/5000 and throws on any unresolved box. Together with the existing n≥21 proof, this leaves only dimensions 3–17 to the earlier dimension-specific checks. The optimized probe and additional endpoint bounds do not by themselves certify dimensions 16 or 17: trial runs left boxes close to the lower top-share cutoff unresolved. This is a limit of the enclosure, not a counterexample.

Verification: exact BigInt replay of the two checkers; analytic assembly as above and in the earlier notes. No new Lean or independent referee certification.

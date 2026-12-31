# QN-17: which affine Pauli decoders are correlation-blind?

Scope: one ideal syndrome round, stochastic Pauli noise, all proper marginals and the syndrome histogram fixed to a strictly positive iid reference. An equalizer is a decoder whose logical success probability is constant over the full calibrated set. The theorem below is a finite Fourier criterion; no experimental or asymptotic claim.

## Criterion and existence for distance at least two

Write the error space as V = (F₂²)^n with the total symplectic pairing. Let S be the stabilizer subspace and χ_h(e) = (−1)^{<e,h>}. For any decoder (deterministic or randomized), let A(e) denote conditional success given e. Then the decoder is an equalizer if and only if A has zero Fourier coefficient at every full-support h outside S.

Proof. A proper marginal fixes the expectation of each Pauli character supported on its coordinate set. Conversely, those character expectations determine that marginal, by Fourier inversion on the smaller product. The syndrome histogram fixes precisely the character expectations for h in S, by Fourier inversion on the syndrome vector. Thus all the calibrated functions are spanned by these observed characters; the rest are exactly the full-support h outside S. Vanishing of their coefficients implies constant success. Conversely, if one such coefficient is nonzero, add or subtract εχ_h to the reference density on the finite set, for ε positive and less than the smallest reference atom. This is still nonnegative and normalized, does not change the calibrated data by character orthogonality, and changes success. This explains the strict positivity hypothesis for necessity.

For a deterministic affine recovery the logical mismatch bits have symplectic check representatives r₁,…,r₂ₖ, each original logical check plus a stabilizer. Success means <e,r_j> = c_j for all j. Its indicator is the product of (1 + (−1)^{c_j}χ_{r_j})/2. Its nontrivial characters are the nonzero elements of span(r_j), each with a nonzero coefficient: the representatives are linearly independent even modulo S. In particular no nontrivial character is in S. Thus an affine recovery is an equalizer **exactly when every nonzero combination of its check representatives omits at least one qubit**. The omitted qubit is allowed to depend on the combination. Under iid depolarizing p with λ = 1−4p/3 the success is 4^(−k) times the signed sum of λ^weight(h) over that span, with sign (−1)^{sum c_j} on each combination. This follows by independence and the three nonidentity character averages on each site. When 0 ≤ p ≤ 3/4, the zero-offset decoder is at least as good as every offset for the same representatives.

Any distance ≥ 2 code has such a decoder: fix any one qubit q. In the local symplectic space, any local vector perpendicular to the projection of S is a single-site normalizer element, hence in S by distance. Every logical representative pairs trivially with these single-site stabilizers, so its local projection lies in the double perp of the projection of S, which is that projection itself. Subtract a stabilizer to zero the representative at q; do this for each logical basis check. This is the one-site case of [Bravyi–Terhal's cleaning lemma](https://arxiv.org/abs/0810.1983). For k > 0 this gives success strictly above 4^(−k) for 0 < p < 3/4, without using the syndrome histogram to prove invariance. This does not imply optimality.

## Exact five-qubit comparisons

The checker enumerates all 16² representative pairs for each of the two codes and verifies the stabilizer ranks, logical bases, distances, and exact profiles of the three nontrivial check weights. Counts are for zero-offset choices; offset choices have the same invariance criterion.

| Code | Affine equalizers | With a common omitted qubit | Weight profiles |
| --- | ---: | ---: | --- |
| QN-16 distance two | 104 | 72 | (2,2,3), (2,3,4), (3,3,3), (3,4,4) |
| Standard perfect distance three | 70 | 70 | (3,3,3) |

In the distance-two row a witness with no common omitted qubit is IIXYY and XXXIZ, obtained by adding generator IXIYI to the second check XIXYZ using phase-free Pauli addition. Its three weights are (3,4,4). The highest affine equalizer success for 0 ≤ λ ≤ 1 has profile (2,2,3), hence (1 + 2λ² + λ³)/4.

QN-16's nonlinear equalizer has a strictly higher success than **every deterministic affine equalizer** for every 0 < p < 3/4. The checker independently checks its invisible character coefficients, confirms nonaffinity, and counts its score advantage against the (2,2,3) representative pair. With x = p/3 and t = (1−p)/x the exact advantage is
\[
x^5(t^4+2t^3-4t^2-2t+3)=x^5(t-1)^2(t+1)(t+3).
\]
It vanishes at both endpoint rates (at p=0 by continuous extension) and is positive in the interior. This comparison does not exclude a non-equalizing affine decoder from having high worst-case success, or mixtures of non-equalizing choices from equalizing. QN-16, not this comparison, identifies when the nonlinear equalizer is minimax.

## Replay

Run `node research/physics-counterexamples/five-qubit-affine-equalizers.mjs`. Replay uses integer sums over all 1,024 error words, not sampling. The Fourier criterion and cleaning implication are written proofs. No priority or referee claim.

## Lean scope

[`CalibrationEqualizer.lean`](lean/CalibrationEqualizer.lean) checks the finite linear-duality step in both directions given a Fourier expansion in observed and invisible modes: an observed-mode expansion fixes success, while a nonzero invisible coefficient gives an explicit nonnegative normalized rival distribution. It also checks sign-flip cancellation and the strict polynomial sign in the five-qubit comparison. Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, warnings as errors; all six audit reports list only the standard axioms. The Pauli Fourier expansion, cleaning and native code census are not yet instantiated in Lean; the census and polynomial coefficients were independently replayed from the hosted JavaScript.

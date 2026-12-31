# QN-18: exact minimax over all mixtures of affine recoveries

We consider a single ideal syndrome round under stochastic Pauli noise. The uncertainty set fixes every proper marginal to that of iid depolarizing noise with per-qubit rate p ∈ [0,3/4]. The results below also hold if the reference syndrome histogram is additionally fixed. Put λ = 1 − 4p/3.

For the QN-16 distance-two five-qubit code, the optimal worst-case logical success probability among arbitrary fixed mixtures of affine recoveries is exactly (1 + 2λ² + λ³)/4. For the perfect distance-three five-qubit code it is (1 + 3λ³)/4. A mixture means sampling an affine map independently of the syndrome and then evaluating it; arbitrary syndrome-dependent selection among maps is not included.

For the distance-two code one deterministic nonlinear recovery guarantees exactly
`(1+2λ²+λ³)/4 + λ²(1−λ²)/8`.
Thus for 0 < p < 3/4 it strictly beats every affine recovery, deterministic or mixed, even under the larger uncertainty set without the syndrome histogram. This does not claim that the nonlinear rule is minimax in the larger set, nor for every p in the smaller set.

## Proof and certificates

For one logical qubit an affine recovery has two logical check words x,z chosen independently from fixed representatives plus the stabilizer. A constant offset assigns signs ε,η. Its iid success is (1 + ε λ^wt(x) + η λ^wt(z) + εη λ^wt(x+z))/4, by expanding the two binary equality indicators. Nonnegative λ makes zero offset optimal for any such pair under iid. The exact census of all 256 pairs in each code is:

| Sorted weights | Distance two | Distance three |
| --- | ---: | ---: |
| 223 | 8 | 0 |
| 234 | 40 | 0 |
| 245 | 40 | 0 |
| 333 | 8 | 70 |
| 335 | 20 | 90 |
| 344 | 48 | 0 |
| 355 | 32 | 90 |
| 445 | 56 | 0 |
| 555 | 4 | 6 |

Each profile is componentwise at least 223 or 333, respectively. Since the iid law belongs to either uncertainty set, the best iid score is an upper bound on worst-case success; a mixture cannot exceed this same upper bound. The minimizing profiles use only proper-support characters, so their zero-offset scores take the upper-bound value on *every* admissible law. For 0 < λ < 1, profiles or offsets differing from these optima are strictly worse already under iid; any affine mixture attaining the optimum must be supported on the minimizing zero-offset pairs.

More generally, for *every* complete ideal-syndrome decoder (including randomized recoveries), the success score has zero Fourier coefficients at all nonzero stabilizers. Each syndrome contains exactly |S| error words per logical class; summing its success score over that syndrome gives |S| regardless of the chosen probability vector over logical classes. A nontrivial stabilizer character is constant within each syndrome, with balanced signs across syndromes. For strictly positive references, Fourier perturbation and this cancellation show that fixing the syndrome histogram does not change which decoders are exact equalizers, although it can still affect the worst-case values of non-equalizers. The replay independently verifies cancellation at all full-weight characters for the QN-16 nonlinear decoder. Its excess over profile 223 is the previous QN-17 polynomial x⁵(t−1)²(t+1)(t+3), with x=p/3 and t=(1−p)/x; this simplifies to λ²(1−λ²)/8 by substitution, with endpoint values by continuity.

Replay: `node research/physics-counterexamples/five-qubit-affine-minimax.mjs`. This exhausts exact representative choices and Fourier sums, not physical measurements. The general syndrome-balance and Pauli model argument is written, not an end-to-end Lean theorem.

[Lean bridge](lean/AffineMinimax.lean): signed profile domination, mixture bound, constant fiber cancellation, and positive excess pass five standard-axiom audits on Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and warnings as errors. Replay with `lake env lean -DwarningAsError=true` on the file using that pin.

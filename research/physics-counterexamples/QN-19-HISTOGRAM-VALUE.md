# QN-19: knowing the syndrome histogram strictly improves minimax decoding

Use the same [[5,1,2]] code and ideal single-syndrome, stochastic Pauli model as [QN-16](QN-16-COMPLETE-DISTANCE-TWO.md). At physical error rate p = 1/3, both uncertainty sets fix every proper Pauli marginal to the iid depolarizing reference. In one set the full syndrome distribution is also known to match. Exact minimax logical success is:

| Calibration | Optimal worst-case success |
| --- | ---: |
| Proper marginals only | 28953 / 59049 |
| Proper marginals and syndrome histogram | 28981 / 59049 |

The difference is **28 / 59049**. Thus QN-18's agreement of the exact-equalizer classes does not extend to minimax value. This is a single-rate exact result, not an experimental or hardware claim.

## Reduction and proof

Write an error word as e in {I,X,Z,Y}^5, and let j(e) count I letters. In units of 9^-5, the iid reference mass is v(e)=6^j(e). The zero-proper-marginal differences are spanned by the 243 tensor products K_a = ⊗(δ_{a_i}−δ_I) where a is full support. To see exhaustiveness, the difference's full-support entries fix the corresponding 243 coefficients directly. After subtracting those tensors, the residual is zero on full support; the vanishing sum along each coordinate determines every remaining entry by descending induction on support size. Hence feasible atoms are v+Kz≥0, with z real and unrestricted except for these inequalities. Normalization follows from the zero margins. Optionally impose H Kz=0, where H sums by syndrome.

Within each syndrome there are four logical classes; W sums atoms by syndrome and class. The optimal known-law success picks a maximum-mass class in every syndrome. For an unknown law the decoder chooses a probability vector in every syndrome. The score is bilinear in the law and these vectors, and both strategy sets are compact convex polytopes. Finite minimax (equivalently LP duality) thus gives an adversary LP minimizing the sum of 16 free maxima y_s, under class inequalities W(v+Kz)≤repeat(y), the nonnegative atom inequalities, and the optional histogram equalities. This uses the same ideal recovery reduction as QN-16, not a restriction to affine or deterministic recovery.

The replay contains one exactly feasible law and one exactly matching lower certificate for each problem. For the inequality matrix X and bound b, the multiplier d≤0 and unrestricted equality multiplier g satisfy dX+gY=c, where c selects the sum of maxima and the equality bounds are zero. Thus every feasible objective is ≥d·b, with equality at the supplied law. In decoder terms the negatives of the class-inequality multipliers form the optimal distribution over logical classes in each syndrome; normalization is separately verified. Both dual and primal values agree exactly, not just within a solver tolerance. The uncalibrated least-favorable law is explicitly checked not to match the histogram.

Run `node research/physics-counterexamples/verify-qn19.mjs`. The verifier regenerates the code and its bins; uses only BigInt; checks all 1,024 atoms, 1,280 four-site marginal cells, 64 class bounds, 259 stationarity coordinates, and both objectives. Numerical LP was used for discovery only. [Lean](lean/HistogramCertificate.lean) checks the abstract lower-certificate inference and exact positive difference on Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, with warnings as errors and only the standard three axioms. Neither the Pauli reduction nor the finite certificate tables are claimed end-to-end Lean checked. No priority or referee claim.

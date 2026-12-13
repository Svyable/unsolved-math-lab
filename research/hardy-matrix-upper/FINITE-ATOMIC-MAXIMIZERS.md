# Why a sharp Gaussian Hardy profile has only finitely many atoms

## Target and result

[The compact Gaussian reduction](COMPACT-SPECTRUM-REDUCTION.md) of [Kovalev's sharp lower Hardy matrix constant](https://arxiv.org/html/2607.17373v1#S6) allowed any countably infinite spectrum, with residual weight represented by a diffuse coordinate. The suspected maximizer has one positive atom and positive diffuse weight. Here we eliminate **all infinite-support maximizers**, without assuming positive diffuse weight or a bound on the number of atoms. Concretely, every global maximizing profile for V below has finitely many positive weights. The same result holds if the coefficient 2 of the atomic fourth powers is replaced by any λ ≥ 0. For the original problem, the finite-atom bracket therefore attains the sharp limiting optimum at some finite level, although the argument gives no level and does not determine the sharp constant. A finite-atom profile can still have diffuse weight, so this does not imply attainment in any finite *matrix dimension*.

The backwards proof is: compact attainment (previous note) → exact scalar stationarity at each atom → accumulating positive atoms force a cubic Taylor identity → the identity forces a bounded-support moment sequence, incompatible with the Gaussian Laplace measure. [Davis's disproof](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/) gives a one-large-coordinate witness and does not optimize over this profile space. No claim of priority or independent review.

## 1. An exact supporting-point identity, without differentiating the profile optimizer

Write b=(b_*,b_1,b_2,…) in the real Hilbert space ℓ²; b_*²=s is diffuse weight and b_i²=β_i are atomic weights. Normalize ||b||₂=1 and take all coordinates nonnegative. Let Z_i be independent N(0,1), put D_Z b=(b_*,Z_1 b_1,Z_2 b_2,…), R=||D_Z b||₂, and define

    N(b)=E||D_Z b||₂,
    g_*(b)=b_* E[1/R],   g_i(b)=b_i E[Z_i²/R].

A zero coordinate contributes zero without any inverse-moment assumption. Almost surely the random images of any fixed pair of ℓ² vectors are in ℓ², and D_Z is injective on their linear span because every Z_i is nonzero almost surely. Thus N is a strictly convex norm (strict triangle inequality for non-positively-collinear vectors). The displayed g is well defined as a continuous linear functional with ||g||₂≤1 by Cauchy–Schwarz. Directly,

    ⟨g(b),b⟩=N(b),    ⟨g(b),v⟩≤N(v) for every v.

Indeed the pairing is E⟨D_Z b/R,D_Z v⟩; Cauchy–Schwarz and then L² integrability also justify infinite-coordinate passage. For the parameter λ, define the differentiable norm off zero

    Q(g) = ((Σ g_i²+g_*²)² + λ Σ g_i⁴)^(1/4)

by taking the ℓ⁴ sum of the ℓ² norm and λ^(1/4) times the atomic ℓ⁴ norm. Its convexity and homogeneity imply for a=∇Q(g(b)) that Q*(a)=1 and ⟨g(b),a⟩=Q(g(b)). If b globally maximizes Q(g(b)), the vector a is nonnegative and nonzero. Normalize and sort the atomic coordinates of a to view it as an admissible profile; normalization leaves g unchanged and sorting leaves Q unchanged. Consequently

    Q(g(b)) = ⟨g(b),a⟩ ≤ N(a) = ⟨g(a),a⟩ ≤ Q(g(a)) ≤ Q(g(b)).

So g(b) norms both a and b for N. Strict convexity forces positive collinearity of a and b: otherwise the midpoint of their N-normalizations has N<1 but pairing exactly 1. This argument avoids any compactness claim for the infinite-dimensional dual sphere or differentiation in zero-weight coordinates.

Put S=||g(b)||₂²>0. With P(t)=exp(−s t²) Π_i(1+2β_i t²)^(−1/2), set

    A(x)=(2/√π)∫₀^∞ P(t)/(1+2x t²) dt.

For every positive β_i, g_i=√β_i A(β_i). The atomic derivative of Q at g is (Sg_i+λg_i³)/Q(g)^3. Thus, dividing the atomic equations a=κ b by b_i, there is a constant C such that

    S A(β_i)+λ β_i A(β_i)^3 = C       for every β_i>0.              (★)

This is a necessary condition, not a sufficient optimum certificate. If s>0 the diffuse coordinate gives C=S A(0) as well.

## 2. Infinite atoms contradict the moment growth

Suppose infinitely many β_i are positive. They have distinct positive values accumulating at 0 by summability. On t≥1, taking any N of the factors with positive β yields P(t)≤C_N t^(−N); no diffuse mass is needed. Thus the measure μ obtained by pushing (2/√π)P(t)dt forward by u=2t² has finite moments m_n=∫u^n dμ for every n. It has positive mass in every interval of (0,∞): the infinite product is strictly positive for each finite t since Σ_i log(1+2β_i t²)≤2t². The transform

    A(x)=∫ (1+xu)^(-1) dμ(u),   x≥0

has all right Taylor derivatives at 0, with formal Taylor series Σ_n (−1)^n m_n x^n (differentiation dominated by n! u^n). No analyticity at 0 is assumed. Equation (★), continuity and β_i→0 give C=S m_0. If the smooth function on the left minus S m_0 had a first nonzero Taylor coefficient at 0, that term would give a fixed nonzero sign on a punctured right neighborhood. Infinitely many zeros rule this out. Therefore as a **formal** power series, after substituting x=−z and dividing by S m_0, the moment series B(z)=Σ_n (m_n/m_0) z^n satisfies

    B=1+α z B³,        α=λ m_0²/S ≥ 0.

If α=0, m_1=0, already impossible. Otherwise the unique formal solution has coefficients α^n times the number T_n of ordered full ternary trees with n internal vertices: the coefficient recursion is obtained by grafting three ordered subtrees. Preorder traversal records an injective binary internal/leaf word of length 3n+1, so T_n≤2·8^n. In particular m_n/m_0≤2(8α)^n. But for any L>8α the actual moment is ≥L^n μ([L,∞)), with μ([L,∞))>0. This is a contradiction for large n.

## 3. Consequences and exact replay

The compactness and tail argument from the earlier note also applies with λ≥0 (only a multiplicative constant changes in the fourth-power difference); hence some maximizing profile exists. The result says more: each maximizing profile is finite-spike plus diffuse. Set T_k to be the maximum over at most k atoms as before. Some finite k has T_k=M∞; no error allowance is needed at that unknown level. The one-spike solution would require an additional support-size bound or global comparison. Do not infer it from (★), a stationarity equation whose finite roots can describe nonmaximizers.

The reusable obstruction is that a positive unbounded-support measure with all moments finite cannot satisfy the cubic stationary transform equation on a sequence tending to zero. It converts infinite spectral stationarity to a concrete moment-support impossibility; it does not require analytic continuation through zero or formal differentiation of an infinite sum of profile objectives.

Replay the exact coefficient check with `node research/hardy-matrix-upper/finite-maximizer-moments.mjs`; the script verifies the grafting recursion against the independent closed form and the exponential bound, not the general analytic argument. The proof of the profile theorem is written, not Lean-certified.

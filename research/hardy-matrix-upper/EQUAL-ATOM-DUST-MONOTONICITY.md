# Equal-atom profiles cannot be sharp, even with diffuse mass

**Target.** The sharp normalized constant in [Kovalev §6](https://arxiv.org/html/2607.17373v1#S6) is determined by the [compact Gaussian profile maximum](COMPACT-SPECTRUM-REDUCTION.md), with fourth-power coefficient λ=2. Davis's [disproof](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/) supplies a lower witness for the maximum, not an optimizer. The [finite-support theorem](FINITE-ATOMIC-MAXIMIZERS.md) allows reduction to finitely many atoms plus possible dust; it does not bound the number of atoms.

**Result.** Holding the number k≥2 of equal positive atoms fixed, the objective is strictly decreasing as diffuse mass increases from zero to one, for every λ≥k/(k−1). In particular no one-level k≥2 profile can be globally optimal at λ=2, even with dust. This closes the unresolved one-level case of [the curvature tests](FLAT-PROFILE-CURVATURE.md). At λ=2 every global optimizer either has one atom and positive dust or has at least two distinct positive atom weights. This does not rule out the latter.

## Proof

By homogeneity, use the unnormalized profile b=(√(2r),1,...,1) with k atomic coordinates. Its dust fraction is 2r/(k+2r). Let N(b)=E sqrt(b_*²+Σ b_i² Z_i²), g=∇N(b), and Q(g)^4=S²+λΣ g_i⁴, S=||g||₂². For r>0 define

    I_j=∫₀∞ exp(−r v²)(1+v²)^(−k/2−j) dv,
    a=I_0/I_1−1.

Write A_0=√(2/π) I_0 and A_1=√(2/π) I_1. Then g_* = √(2r) A_0 and each g_i=A_1, by the Laplace representation after v=√2 t. For H=∇²N(b), homogeneity gives Hb=0. Differentiating inside the expectation is valid on each neighborhood with b_*>0: the norm of the second derivative is dominated by a constant times 1+ΣZ_i². Also H(e_*,e_*)=E[(Σ Z_i²)/(2r+Σ Z_i²)^(3/2)]>0. Thus the sign of dQ(g(b))/dr is the sign of

    (∇Q(g))_* − √(2r) (∇Q(g))_1,

since the atomic components of ∇Q are identical and the chain rule pairs the gradient with H e_* times 1/√(2r). Multiplying this expression by Q(g)^3/√(2r) gives S(A_0−A_1)−λ A_1³. As S=A_1²[k+2r(1+a)²], the derivative has the sign of

    L_k(r) − λ,     L_k(r)= a[k+2r(1+a)²].

Now let V have density proportional to exp(−r v²)(1+v²)^(−k/2−1) on [0,∞), so E[V²]=a, and denote E[V⁴]=m. As in [the curvature note](FLAT-PROFILE-CURVATURE.md), integrating the derivatives of v and v³ times the density yields

    2r m = 1−(k−1+2r)a.

For clarity, the first integration gives 1=2ra+(k+2)E[V²/(1+V²)]. The second gives 3a=2rm+(k+2)(a−E[V²/(1+V²)]), yielding the stated identity. The density is a mixture of normalized half-normals with strictly positive rates r+h, h>0, by the gamma integral. Conditional fourth moments equal three times the squared conditional second moment; Jensen gives m≥3a². Also 0<a<1/(k−1)≤1: at r=0 the mean is 1/(k−1) by the same integrations (the boundary v³ density tends to zero for k≥2, and the r-term is omitted), while exponential tilting by exp(−r v²) strictly lowers the mean of the nonconstant variable V². For example this follows by writing its covariance with exp(−r V²) as half the expectation of the product of the two independent-copy differences, which is strictly negative.

Substituting the moment identity eliminates k:

    L_k(r) = 1+a+2r(2a²+a³−m)
           ≤ 1+a−2r a²(1−a)
           < k/(k−1).

This proves strict decrease for positive r, hence also comparison with the endpoints by continuity (as established in the compact reduction). At λ=2 the zero-dust rank k≥3 profiles already fail the pair-split test. Rank two gives π²/8; rank one with zero dust gives 12/π²<π²/8, and the pure-dust objective is 1. The Davis strict witness exceeds π²/8. This excludes all these cases without extrapolating the local split test in the presence of dust.

## Verification and next gap

Run node research/hardy-matrix-upper/equal-atom-dust-monotonicity.mjs to replay the rational sign algebra under the two proved moment constraints. It is not a quadrature proof or a Lean certificate. The prior-source check found Davis's witness family and the original conjecture, not an exact optimizer classification; no priority claim. The next real gap is to rule out distinct atom weights, or produce an explicit such profile exceeding the best one-spike value. Another scan of flat ranks is not useful.

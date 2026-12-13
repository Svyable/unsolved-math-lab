# Closing the real Hardy upper bound in every dimension

**Scope.** This is a computer-assisted proof package for the **upper** inequality (6.6) in [Kovalev, Hardy-type norms of matrices](https://arxiv.org/html/2607.17373v1#S6), for real n×n matrices and every n≥3. It is not a claim about the other side of Conjecture 6.1. The analytic reductions and exact integer certificates are both part of the proof. No Lean kernel replay of the full proof, external referee review, or priority claim.

Normalize squared singular values of B to a vector β of mass one. Define m=max βᵢ. For the other matrix use a nonnegative singular-value list a aligned with B, justified by von Neumann's trace inequality. Put S=1−m, Q_t=Σ_(i>1) βᵢ², and q=√Q_t/S when S>0. The large-dimensional middle range is 1/4≤m≤4/5, so S>0. There 0≤q≤1 and q² S≤m by the maximum-entry constraint.

## 1. Two Gaussian comparisons

Write h(β)=E√(Σ βᵢGᵢ²) for independent standard real normals. The spherical ratio is the Gaussian ratio times F_n, from [the radius normalization](README.md). For n≥37 use F_n≤F₃₇; for 33≤n≤36 use F_n≤F₃₃ and q²≥1/(n−1)>1/36. Both radial factors use the exact odd-dimensional Gaussian radius recurrence. The dimension no longer appears in the parameter boxes.

**Lower bound on h using a gamma tail.** For t≥0, convexity of g(x)=log(1+x)/x (use g(x)=∫₀¹(1+vx)⁻¹ dv) and Jensen with probabilities βᵢ/S give

    Σ_(i>1) log(1+2t βᵢ) ≥ q⁻² log(1+2t S q²).

This is interpreted by its continuous limit when q=0. Thus h is bounded below by the half-moment for X=mχ₁²+Sχ_ℓ²/ℓ with ℓ=1/q², where the chi-square law is defined for any positive real degrees of freedom. The direction follows by integrating one minus the Laplace transform. If q≤q₊, use any positive ℓ≤1/q₊² instead: the map ℓ↦ℓ log(1+a/ℓ) increases for a≥0, so lowering ℓ enlarges the Laplace transform and lowers the half-moment. With ℓ fixed, the lower bound is concave in m; check both m endpoints of each box.

**Upper bound on the Gaussian H₄ dual.** Pad β with as many zeros as desired. The Gaussian dual is unchanged by padding, since an added A-coordinate contributes nothing in the numerator and only increases its H₄ norm. For every padding dimension, drop the upper cap on the tail entries in the [pinned moment maximization](PINNED-MOMENT-ENVELOPES.md). At fixed m, S and Q_t, one largest tail entry and equal remaining entries maximize the dual. This use of the unconstrained extremum does not require the new largest tail entry to be ≤m. The largest tail entry tends to S q as the padding dimension tends to infinity; the remaining mass S(1−q) becomes flat.

More explicitly, choose any two rational probe weights x,y≥0 with x+y≤1; distribute the remaining probe weight evenly on the flat padded tail. Use the two Cauchy–Schwarz bounds in [the affine dual enclosure](PINNED-ENVELOPE-EXACT.md), in Gaussian units, then pass to the finite-polynomial limit of their bound. The fourth power of the Gaussian dual is at most

    (1+2x²+2y²) [m/(1+2x)+S q/(1+2y)+S(1−q)]².

The edge q=1 also follows directly or by continuity. The bracket decreases in q at fixed m and is affine in m at fixed q. Evaluate at q₋ and the two m endpoints of a box. Floating estimates only choose x,y; every rational probe is admissible and every acceptance is exact.

The [Lean-checked gamma-tail lemma](GAMMA-TAIL-LEAN.md) proves the logarithmic comparison with an explicit nonnegative cubic correction and exact equality cases. The matrix theorem and box certificate are not yet kernel-checked.

## 2. Directed half-moment computation

For the gamma comparison X in §1, let L(u²)=E exp(−u²X) and f(u)=(1−L(u²))/u², with f(0)=1. Then

    E√X = (1/√π) ∫₀^∞ f(u) du.

The identity follows from the elementary integration-by-parts formula for a nonnegative constant X and Tonelli. On u≥U use f(u)≥[1−L(U²)]/u², giving an exact expression for the lower tail contribution to the integral. On [0,U], integrate by composite trapezoids. To get the error direction rigorously, write f(u)=E ∫₀^X exp(−s u²) ds. The integral over u≥0 of the absolute second derivative of exp(−s u²) is 2 sup|d exp(−s u²)/du|=2√(2s/e)≤2√s. Therefore ∫|f″|≤(4/3) E X^(3/2)≤4, using E X²≤3. The trapezoid error in absolute value is at most (mesh²/8)∫|f″|; this follows on each subinterval by two integrations by parts with the quadratic remainder kernel. The mixture argument also justifies the bound by first applying it under the positive integral, without requiring a derivative at u=0.

The replay uses U=20, mesh 1/64, and subtracts 1/8192. It rounds L upward using positive fixed-point inverse factors, repeated directed square roots, and directed multiplication. Specifically ℓ=j/64 with j=floor(64/q₊²), capped at 65536, and the exponent ℓ/2=j/128 uses up to seven square roots followed by integer powering. This caps the approximating degrees of freedom, not any original dimension. The factor 1/√π is rounded downward to 564189/10⁶ (using π<355/113); the exact radial factors to the fourth power are bounded upward using π>333/106. Compare fourth powers by integer cross multiplication. A box is pruned only by the necessary condition q²(1−m)≤m.

The exact replay covers n≥37 on the full q interval and covers 33≤n≤36 on q≥1/6. Both comparisons have a strict factor 5001/5000. See [the audit](REFEREE-AND-EQUALITY.md) for counts and equality cases.

## 3. Cover of dimensions and parameters

- n=3–6: the earlier exact finite-dimensional comparisons linked in [the index](README.md).
- n=7–32: [the pinned continuous box certificate](PINNED-ENVELOPE-EXACT.md), with an optional redundant 33–36 replay recorded in [the run totals](pinned-envelope-33-36.json).
- n≥33 and m≤1/4: [the stable-rank-four proof](MOMENT-REFINED-STABLE-RANK.md), valid from n=16 onward.
- n≥33 and 1/4≤m≤4/5: §§1–2 above.
- n≥33 and m≥797/1000: [the one-spike guardrail](HIGH-SPIKE-GUARDRAIL.md). The overlap with the previous line is intentional.

The sharp upper constant is one. For nonzero A and B, equality in the absolute-value inequality holds exactly when B is a scalar multiple of an orthogonal matrix and A is a nonzero scalar multiple of B. In the signed inequality A must be a positive multiple of B. If either input is zero, equality holds. See [the equality proof](REFEREE-AND-EQUALITY.md).

Replay this new part from the repository root:

    node research/hardy-matrix-upper/middle-strip.mjs
    node research/hardy-matrix-upper/high-spike-guardrail.mjs

Suggested proof-move name: **split-tail sandwich**. Replace one difficult distribution by two different bounds with the same pinned mass and second moment: a gamma control for a half-moment and a diffuse-tail limit for a norm dual. Neither comparison says that those two different spectra jointly extremize the ratio.

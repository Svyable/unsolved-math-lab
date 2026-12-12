# The one-spike Hardy candidate is unique and resists splitting off a small second atom

## Exact target and result

In the [compact Gaussian form](COMPACT-SPECTRUM-REDUCTION.md) of [Kovalev's sharp Hardy constant](https://arxiv.org/html/2607.17373v1#S6), set V=Q(g)^4=||g||₂⁴+2Σ_atomic g_i⁴. The earlier arguments allow a global optimizer with a single atom and dust, or with several genuinely unequal atomic weights. Here we settle the first branch completely: there is a unique one-atom-plus-dust maximizer, it lies in the interior, and it is strictly stable against replacing an infinitesimal amount of its dust by a second atom at fixed first atom.

The exact parameter is the unique r₀>0 solving

    a(r)[1+2r(1+a(r))²]=2,
    a(r) = [∫₀∞ v² e^(−r v²)(1+v²)^(−3/2) dv]
           / [∫₀∞ e^(−r v²)(1+v²)^(−3/2) dv].

A certified rational bracket is 1/100<r₀<1/80, corresponding to dust fraction 2r₀/(1+2r₀) between 1/51 and 1/41. This specifies the exact one-spike value with a unique root and no numerical guess. It does **not** rule out an optimizer with a substantial second atom or more. [Davis](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/) used one large coordinate and diffuse tail as a strict lower witness, not to establish this uniqueness or stability.

## 1. The derivative has exactly one sign change

Use unnormalized input b=(√(2r),1), taking the first coordinate as dust. As in [the equal-atom note](EQUAL-ATOM-DUST-MONOTONICITY.md) (its derivative computation also applies for k=1 at positive r), let L(r)=a[1+2r(1+a)²]. The derivative of Q(g(b)) has the sign of L−2. Write m=E[v⁴] under the probability density proportional to e^(−r v²)(1+v²)^(−3/2). The two moment identities are

    a'=−(m−a²)<0,           2rm=1−2ra.

Differentiation follows from positive r; the second identity is the same two integrations by parts as in the linked equal-atom proof. Also m>3a² by the nondegenerate mixture of centered half-normal densities there. As r↓0, a→∞ by monotone convergence of the numerator and finite denominator. As r→∞, substituting w=√r v and using dominated convergence yields ra→1/2 and a→0, so L→1.

At a zero of W=L−2 we have 0<a<2 and 2r=(2−a)/(a(1+a)²). Substituting in m>3a² yields 4a²−3a−1>0, hence a>1. Also

    L'=2a(1+a)² − (m−a²)[1+2r(1+a)(1+3a)].
 
At W=0 the sign of L' is the sign of

    P(a) = −2a⁴+4a³−8a²+6a+2.

More precisely L'=P(a)/(2−a). This follows on inserting m−a²=a(1+a)(2a−1)/(2−a). The polynomial is strictly decreasing on [1,2], because P(1+t)=2−6t−8t²−4t³−2t⁴. Its values at 1 and 2 are 2 and −18, so it has exactly one zero there, a_c.

It follows that along increasing r, zeroes of W have strictly negative derivative while a>a_c, and strictly positive derivative while a<a_c. The possible tangent zero at a=a_c is a strict local minimum: in a neighborhood one can write r=(W+2−a)/(2a(1+a)²) and express W'=F(a,W) smoothly, with F(a,0)=P(a)/(2−a). At tangency W''=F_a(a,0)a'>0. A positive-derivative or tangent zero would give W>0 just to its right. Since W is eventually negative it would have a later zero approached from above, where the derivative must be nonpositive. That is impossible because a strictly decreases, so all later zeroes would have positive derivative. Thus every zero has negative derivative; the endpoint signs give existence, and two negative crossings would require an intervening nonnegative crossing. There is exactly one root, with W positive before and negative after. This proves uniqueness and strict maximality throughout the one-spike family, including both endpoints by continuity.

## 2. A small second atom cannot improve this candidate

Let s=2r₀, b=(√s,1,0), R=(s+Z₁²)^(1/2), A₀=E[R⁻¹], J=E[R⁻³], S=||g||₂². Move τ² from dust to a new atom: b_τ=(√(s−τ²),1,τ). Its squared random radius is R²+τ²(Z₂²−1). At τ=0 the objective gradient in the active dust and atom coordinates is 4Cb, C=S A₀, because the one-spike stationarity equation gives the same derivative-to-coordinate ratio on both coordinates.

Rotate the dust/new-atom plane so b_τ is aligned back with b and let g̃_τ be the similarly rotated gradient of N. The old atom is unchanged by the rotation. The changes in the projected active coordinates from g_0 are O(τ⁴); the new orthogonal component of g̃_τ is O(τ³). Indeed the original dust and new atom components have leading parts proportional to (√(s−τ²),τ), with errors O(τ⁴) and O(τ³), respectively. The first old-atom correction is at order τ⁴ since E(Z₂²−1)=0. These expansions follow from Taylor's formula for x^(−1/2) with x≥s/2 for |τ| small and all required Gaussian moments finite. In the dust component the first variation of the inverse radius also vanishes by the same centering. The aligned dust projection of the new atom's error is O(τ⁴).

Euler's identity then gives ⟨b,g̃_τ−g_0⟩=N(b_τ)−N(b)=−J τ⁴/4+O(τ⁶) by the Taylor expansion of sqrt and E(Z₂²−1)²=2. The norm term in V is invariant under the rotation and the O(τ³) orthogonal component only contributes at order six. The old atom's fourth-power term is unaffected by rotating. The new atom's fourth power contributes 2 A₀⁴ τ⁴+O(τ⁶). Consequently

    V(b_τ)−V(b) = (2 A₀⁴−C J) τ⁴+O(τ⁶).

To see the sign, the Laplace representation gives J/A₀=(a+m)/(1+a) at r₀, while stationarity gives 2 A₀²/S=a(1+a)². Thus the sign is that of a²(3+3a+a²)−m. Multiply by (2−a)/a>0 and substitute m=1/(2r₀)−a. The sign becomes that of

    D(a)=1+3a+2a²−a³−a⁴.

The exact rectangle certificate below proves a(1/80)>5/3, so a(r₀)>5/3 by strict monotonicity. D is negative throughout [5/3,2]: D(5/3)=−64/81 and D'''(a)=−6−24a<0, while D' and D'' are already negative at 5/3. This proves an actual fourth-order loss for the specified transfer, not merely a zero first derivative. It is not a stability certificate for every other core weight or for finite perturbations of the whole compact profile.

## 3. Reproducible exact checks and remaining gap

Run node research/hardy-matrix-upper/one-spike-stationarity.mjs for the two certified integral bounds. Each I_j uses 16,384 monotone rectangle subintervals of width 1/512 on [0,32], with exp and square-root values enclosed by fixed-point integers. For x≥0 at nodes, (1−x/65536)^65536≤e^(−x)≤(1+x/65536)^(-65536) (the left base is positive); rounded squaring preserves each enclosure. The tail of either integral is bounded by e^(−r·32²)/(64r), by integrating the Gaussian with a factor v/32≥1. Rounding is directed throughout. The script checks L(1/100)>2, L(1/80)<2 and the final moment lower bound by integer comparisons; decimal numbers in output are illustrative only.

This is a written analytic proof with a finite exact certificate for a scalar bracket, not a Lean proof or a historical priority claim. The next genuine gap is now global: exclude all unequal-weight competitors or find one beating this exact one-spike value. There is no reason to keep optimizing the one-spike family or to scan equal-weight profiles again.

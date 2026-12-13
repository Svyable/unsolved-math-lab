# Sharp pinned spectral envelopes for the Hardy problem

This gives a rigorous reduction of [Kovalev's upper bound (6.6)](https://arxiv.org/html/2607.17373v1#S6) to a sufficient inequality in **two real variables per dimension**, with explicitly computed endpoint spectra. The bound itself is not proved by this reduction. The spectral compression of the Gaussian half-moment arose in a parallel audit; below it is checked and paired with an independent exact extremum for the H₄ dual.

## 1. Common moment-extremum mechanism

Let β have nonnegative entries, mass S and square sum Q. For a moment-preserving change of a triple (x,y,z) its first two elementary symmetric functions stay fixed. Thus for every c>0 the derivative of the triple's contribution to the product Π(1+cβᵢ) has the sign of the derivative of xyz.

The same sign rule applies to a differentiable objective F whose coordinate derivatives at a vector are the restrictions of a common strictly convex real function g, allowed to depend on the whole vector. For distinct triple entries, interpolate g on the three entries by a quadratic. The constant and linear terms give zero on the derivative along the moment slice; the quadratic coefficient is the strictly positive second divided difference of g. Since x³+y³+z³ is a constant plus 3xyz on the slice, the sign assertion follows. Endpoint ties are handled by moving a short distance to a distinct triple and using continuity.

To make xyz smaller in a positive triple x≤y<z, take the first coordinate u=x−ε and solve for the other two from fixed sum A=x+y+z and square sum. The discriminant is strictly positive at ε=0. The new product minus the old is

    −ε(x−y)(x−z) + ε²(3x−A) − ε³ < 0.

Thus a minimum among all spectra has all positive entries equal except possibly the smallest. For the maximum, if two positive entries and a zero occur, move zero to ε and recover the other two by the moments. The discriminant is (z−y)²+2Aε−3ε²>0; the two roots remain positive. The product increases (its derivative with respect to u at zero equals yz>0). Thus a maximum has full support unless Q=S². Among positive entries x<y≤z, increasing z while recovering the other two increases the product: the difference is ε(z−x)(z−y)+ε²(3z−A)+ε³>0. Hence all but the largest entry are equal at a maximum. If only two coordinates remain, the unordered pair is determined by the moments; flat and zero-mass cases are immediate.

## 2. The two objectives and pinned extrema

For the lower bound put F=Π(1+cβᵢ) and normalize the full mass to 1. For the upper bound denote by D_n the polar of the spherical H₄, in units of the H₁ operand's spherical RMS. On the squared, mass-one spectrum it is

    D_n(β)=(1+2/n)^(1/4) sup { Σ aᵢ√βᵢ : aᵢ≥0,
                                         (Σ aᵢ²)²+2Σ aᵢ⁴ ≤ 1 }.

The feasible fourth-power body is strictly convex; at nonzero β the maximizing a is unique and has exactly the support of β. Positivity on that support follows by adding a small missing coordinate (first-order gain, second-order constraint cost); a zero βᵢ cannot consume constraint budget at an optimum. Let wᵢ=aᵢ²/Σaⱼ² and M=Σ wᵢ(1+2wᵢ)². The multiplier equation is βᵢ=wᵢ(1+2wᵢ)²/M. Differentiation of the support value gives ∂D_n/∂βᵢ proportional to 1/(1+2wᵢ) with the same positive multiplier for every i on the support. Indeed the envelope derivative at fixed a is proportional to aᵢ/√βᵢ. With M fixed at the vector under study, w is the inverse of the strictly increasing convex function w↦w(1+2w)² evaluated at Mβᵢ. That inverse is concave, so composing with the strictly convex decreasing map w↦1/(1+2w) yields a strictly convex coordinate gradient. The same triple argument applies to D_n; on boundary-changing triples, use smoothness after all three entries are positive and continuity at the endpoint. These derivative claims use the unique maximizer and the standard differentiability of a support function where the maximizer is unique; equivalently, bound forward and backward difference quotients by the old and new maximizers and use their continuity.

Pin one top entry m=max βᵢ and write s=Σβᵢ². The tail has length n−1, mass S=1−m and square sum Q=s−m².

- **Minimum spectrum L (for the product and D_n).** If S>0 and Q<S², set k=ceil(S²/Q) and take k−1 entries b, one a, and zeros, where b=[S+√((kQ−S²)/(k−1))]/k and a=S−(k−1)b; if Q=S² use one entry S. Append the pinned m. The unbounded-cap minimum is feasible at the pinned cap: for any cap c, filling it repeatedly and leaving at most one partial entry maximizes the square sum at mass S. This follows by transferring mass from the smaller of two underfilled positive entries into the larger. The resulting maximal square sum is strictly increasing in c on [S/(n−1), S] (within each interval between S/j, its derivative is 2j((j+1)c−S)>0 in the interior). The compressed tail inverts this maximum, so b≤m.
- **Maximum spectrum U (for the product and D_n).** Compute the unconstrained maximum shape in the remaining r entries: one top entry [S+√((r−1)(rQ−S²))]/r and r−1 equal entries sharing the remaining mass. If the top fits below m, stop. Otherwise every maximum saturates one additional cap m: if not, an improving unconstrained perturbation above can be performed locally without reaching m, unless the spectrum already has the uniquely determined maximum shape. Pin one more m, replace (S,Q,r) with (S−m,Q−m²,r−1), and repeat. Feasibility after each saturation follows from compactness and this argument applied to a maximum. At terminal maximal cap-filled energy or zero mass return the forced spectrum. There are at most three groups of positive entries in either spectrum.

These extrema are attained and unique up to permutations at fixed moments and cap (the pinned largest entries are interchangeable). This is not a claim that a single spectrum extremizes the Hardy ratio.

## 3. Exact reduction and scouting

For Gᵢ independent standard normal set h(β)=E√(ΣβᵢGᵢ²) and J(n)=E||G||/√n. The Gaussian Laplace transform is Π(1+2tβᵢ)^(−1/2). Integrate one minus this transform against t^(−3/2)/(2√π). The product minimum gives h(β)≥h(L), which is exact at L. This improves the [gamma envelope](GAMMA-ENVELOPE.md) away from flat nonzero spectra, and incorporates m without losing its mass.

Consequently every admissible spectrum with statistics (m,s) obeys

    spherical H₄ dual / spherical H₁ ≤ J(n) D_n(U) / h(L).

It suffices to show the right side is ≤1 over its feasible (m,s) in each n. The extrema for the two factors are separately sharp; their quotient is only an upper bound, so a value over one is not a counterexample. It matters that m is pinned: with only s=1/2 fixed in n=3, the extremizers are (1/2,1/2,0) for h and (2/3,1/6,1/6) for D_n. Testing a proportional to (3,2,2) in the latter variational formula already gives an upper-envelope ratio greater than one: its fourth power is at least 51200000/(500580π⁴)>1 using π<22/7. Thus even the sharp unpinned separate envelopes cannot prove the theorem.

`node research/hardy-matrix-upper/pinned-envelope-scout.mjs` tests the reduction with floating-point quadrature, a scalar dual search and dimension 7,10,16,32,120,9999, 1,239 feasible points each. In this check the two-variable upper bound never exceeded one outside numerical tolerance. This is scouting only: endpoint neighborhoods, the transition between support sizes, quadrature errors and the unbounded dimension must all be addressed. The code also checks the unpinned failure using exact integer arithmetic. The next rigorous test is a directed interval enclosure for fixed n=7 through a continuous box decomposition, starting outside the already-proved stable-rank region. The independent Lean-sized core is a three-coordinate moment-preserving product or divided-difference lemma; no kernel check yet.

Related context: [Hallman's Gaussian trace-estimation paper](https://arxiv.org/html/2411.15454v1) uses weighted chi-square Laplace transforms and majorization for a different tail comparison. This note does not assert priority for the general moment extremizers.

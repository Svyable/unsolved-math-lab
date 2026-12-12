# All sharp Hardy profiles have at most two atoms

## Result

In the [compact Gaussian reformulation](COMPACT-SPECTRUM-REDUCTION.md) of [Kovalev's sharp Hardy constant](https://arxiv.org/html/2607.17373v1#S6), **every maximizer for the Hardy coefficient λ=2 has at most two positive atomic weights**, with optional diffuse mass. If two weights occur they are distinct. The one-atom branch already has an [exact unique optimizer](ONE-SPIKE-STATIONARITY.md). The remaining comparison is therefore a single two-parameter family (or one parameter without diffuse mass), not an optimization over arbitrarily many atoms or an unknown integer multiplicity. No value of the sharp constant or finite-dimensional attainment is claimed.

The [two-weight theorem](TWO-WEIGHT-THEOREM.md) leaves only the case of k copies of a larger weight and one smaller weight. The argument below rules out every k≥2. It uses the moment identities for the largest weight; the positive-dust and zero-dust cases give different contradictions.

## 1. Normalize the largest weight

Scale the squared weights to k copies of 1, one weight y with 0<y<1, and diffuse weight s≥0. Homogeneity leaves the objective unchanged. Use the Laplace representation for A from [the finite-support proof](FINITE-ATOMIC-MAXIMIZERS.md). Give v∈[0,∞) probability density proportional to

    exp(−s v²/2) (1+v²)^(-k/2−1) (1+y v²)^(-1/2).

Write U=v², a=E U, m=E U² (the latter only used when s>0), and

    r(U) = (1+U)/(1+yU),   j = E[U/(1+yU)],   b = E r(U) = 1+(1−y)j,
    d = E[U/(1+U)].

The normalization is that of A(1), so A(0)/A(1)=1+a, A(y)/A(1)=b, −A'(1)/A(1)=d, and S/A(1)²=k+y b²+s(1+a)² for S=||g||². Integrating the derivatives of v times the density and v³ times the density yields

    1 = s a+(k+2)d+y j,
    1 = (k−1+s)a+s m+y E[U r(U)].                              (1)

For s=0 omit s m rather than define 0 times an infinite moment. Both integrations remain valid at s=0: the density is O(v^(-k−3)), so the v³ boundary term vanishes for k≥2. In particular 0<a<1/(k−1)≤1. All other displayed expectations are finite. When s>0, the density of v is a positive mixture of normalized half-normal densities, by the gamma integral on each inverse power; conditional fourth moments are three times the square of the conditional second moment. Thus m≥3a².

## 2. Positive diffuse mass is impossible for k≥2

At a maximizer with s>0, the shared atomic and diffuse supporting-point equation gives

    2 = a[k+y b²+s(1+a)²] =: L.

Use (1) to rewrite

    L = 1+a + s(2a²+a³−m) + y[a b²−E(U r(U))].

The s term is nonpositive because m≥3a² and a<1. Since r is increasing, E(U r(U))≥a b (take an independent copy of U and expand the covariance). Meanwhile y a b≤y E(U r(U))≤1−a by (1). Consequently

    L ≤ 1+a + y a b(b−1) ≤ 1+a +(1−a)(b−1) < 2,

as 0≤b−1≤j≤a<1. This is incompatible with stationarity.

## 3. Without dust, the repeated largest weight has positive split curvature

Put s=0. Use the [pair-splitting identity](FLAT-PROFILE-CURVATURE.md) for the largest weight: a necessary condition at the maximum is f'(1)≤0 for f(t)=S A(t)+2t A(t)^3 with the profile held fixed. Its sign equals that of

    2 − (k+y b²+6)d.

By (1), positivity is equivalent to

    2(k+2) > (k+y b²+6)(1−y j).

If k≥3, then b≤1+(1−y)/(k−1). The function y(1+(1−y)/(k−1))² is increasing on [0,1]: its derivative factors as (1+(1−y)/(k−1))(1+(1−3y)/(k−1))≥0. Thus y b²≤1, and the right side is strictly less than k+7≤2(k+2), since yj>0.

If k=2, the desired inequality reduces to j(8+y b²)>b². Because y≤1, j≥d, and (1) gives j≥1/(4+y)≥1/5. Also b≤1+j, and j≤a<1. Hence

    j(8+y b²)−b² ≥ 8j−(1+j)² = −j²+6j−1 ≥ 4/25 > 0.

The quadratic is increasing on [1/5,1]. Thus f'(1)>0 in both cases. Splitting the repeated largest weight strictly increases the objective, contrary to maximality.

## Certification scope

Run `node research/hardy-matrix-upper/repeated-large-atom.mjs` for exact rational checks of the two exclusion inequalities. The moment, optimization, and curvature arguments are a written proof, not a Lean certificate. The source check found Davis's one-spike counterexample and Kovalev's original problem, not this support-size reduction; that is not a claim of historical priority. Next step: compare the two-atom family with the one-atom optimum, or formalize the proof chain for this reduction.

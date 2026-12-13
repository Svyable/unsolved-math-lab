# A uniform lower dust cutoff on the two-atom Hardy branch

## Pinned result

In the [compact Hardy problem](COMPACT-SPECTRUM-REDUCTION.md) from [Kovalev §6](https://arxiv.org/html/2607.17373v1#S6), any global maximizer with two atoms and positive dust, normalized to (√s,1,√y), 0<y<1, must have

    1/8300 < s < 1/28.

The upper cutoff is [previous work](TWO-ATOM-DUST-CUTOFF.md). The new lower cutoff is uniform in y and excludes the singular s→0 edge from a rigorous global enclosure of stationary candidates. It does not assert that an interior maximizer exists or rule out the remaining rectangle.

## Analytic upper bound near the edge

Let g1,g2 be the atomic Gaussian gradient components, g_* the dust component, and V=(g1²+g2²+g_*²)²+2(g1⁴+g2⁴). For fixed y both nonnegative atomic gradients are no larger than their values at s=0, since increasing s only increases the common pointwise denominator. Let U0 be the squared Euclidean norm of that zero-dust gradient. One has U0≤π/4: the planar Gaussian norm satisfies N(b)≤(√π/2)||b||₂, by concavity in the normalized squared weights and symmetry (the maximum occurs when the two weights are equal). At equal weights the expectation is √π/2 by the Rayleigh radial integral. The supporting gradient of a norm is bounded in Euclidean norm by this same domination constant.

By the [stationarity equations](TWO-ATOM-SADDLE.md), aP=2, a=EU<2, and g_*²=s(1+a)²g1². Also g1≤E|Z|=√(2/π), by the pointwise inequality Z²/R≤|Z| with the largest atom normalized to 1. Thus at every interior stationary point d:=g_*²≤144s/25 by π>25/8. Using the dimension-two bound V(0,y)≤π²/8 established in the saddle note, we obtain

    V(s,y) ≤ V(0,y)+2U0 d+d² ≤ π²/8 +(π/2)d+d².

For s≤1/8300 the right side is at most (355/113)²/8 +(11/7)·144/(25·8300) + [144/(25·8300)]². This bound uses stationarity; it is not an upper bound with the stated constant for every point on the edge strip.

## Independent rational lower witness

Use the one-atom/dust test s=1/40, as in [Davis](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/#2-one-large-coordinate-and-many-small-coordinates), but directly bound its compact Gaussian integrals. For a standard normal Z set a0=E[Z²/√(Z²+1/40)] and b0=E[1/√(Z²+1/40)]. The independent directed certificate gives a0>77674/100000 and b0>208391/100000. Substitution in (a0²+b0²/40)²+2a0⁴ is already strictly larger than the above edge upper bound by exact integer cross-multiplication.

The replay uses 524,288 equal cells of width 1/65536 on [0,8] and discards the positive tail. The reciprocal integrand decreases, so right endpoints bound it below. The numerator integrand x² exp(−x²/2)/√(x²+1/40) is unimodal: its derivative has the sign of −x⁴+(1−1/40)x²+2/40 for x>0. Thus the smaller endpoint bounds each cell from below. Grid exponentials are generated with directed fixed-point products: the first ratio is at least 1−h²/2, and the ratio update factor is at least 1−h², with h the step width, using exp(−u)≥1−u. Rounding both ratios and every product down preserves the bounds. An integer square-root upper bound on each denominator and the lower factor 797884/10⁶ for √(2/π) complete the directed arithmetic.

Run `node research/hardy-matrix-upper/two-atom-lower-dust.mjs`. The analytic comparison is written and the finite certificate exact, not Lean-checked. Next: use this lower dust cutoff with the previous upper cutoff to enclose remaining stationary moment pairs; controlling y→0 and merging with the one-spike comparison remain necessary.

# Kovalev’s upper bound in dimension three: repeated singular values

**Proposition.** Let A and B be real 3-by-3 matrices. If either matrix
has a repeated singular value, then

    |tr(AᵀB)| / 3 ≤ H₄(A) H₁(B).

Consequently a dimension-three violation of the upper bound in
[Kovalev (6.6)](https://arxiv.org/html/2607.17373v1#S6) requires three
positive, pairwise distinct singular values on **both** sides, by the
separate rank-two barrier. This proves a continuous spectral slice, not
the remaining all-distinct case. The advertised [Davis disproof](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/)
concerns the separate lower bound, not (6.6).

## Reduction to one variable

Use von Neumann's trace inequality to align nonnegative singular values.
If either list is unchanged by a transposition, average the other list
with its image under that transposition. The inner product is unchanged
and the relevant Hardy norm cannot increase (it is a convex norm
invariant under permutation). This allows us to assume the corresponding
pair of coordinates coincide on both sides. Normalize the largest
coordinate of B to 1. The multiplicity m of the designated high value 1
is 1 or 2; write l=3−m, and the other value is t in [0,1].
The case of a zero matrix is immediate.

Let A(s) have m entries 1 and l entries s, and put

    K = m + 2 + l s²,   N = s(m + (l + 2)s²),   t = N/K,
    D = (m + l s²)² + 2(m + l s⁴).

The map s→t increases from 0 to 1: the numerator of its derivative is
m(m+2) + [3(l+2)(m+2)−ml]s² + l(l+2)s⁴ > 0. Moreover the gradient of
H₄ at A(s) is proportional to B(t) on the full diagonal vector space.
Thus the supporting hyperplane inequality for the differentiable norm
H₄ gives the exact maximum of the trace divided by H₄, achieved at A(s).
Indeed, H₄(A(s))⁴=D/15 by the spherical fourth moments, and the aligned
trace divided by 3 is (m+l s t)/3=D/(3K). The fourth power of the maximum,
denoted d(t)⁴, is therefore

    d(t)⁴ = 5 D³ / (27 K⁴).

Both H₁(B(t)) and d(t) increase weakly with t. For d, restrict the dual
optimization to nonnegative vectors (the norm depends only on magnitudes).
It remains to show H₁(B(t))≥d(t) for both multiplicity cases.

## Exact continuous certificate

Write W for the spherical squared weight on the l low coordinates.
The integrand for H₁ is sqrt(1−W+t²W). Subtract its weighted linear
mean 1−W+tW and rationalize: the difference is
W(1−W)(1−t)²/(sqrt(1−W+t²W)+1−W+tW) wherever the denominator is nonzero.
Since the denominator is at most 2 and E W(1−W)=ml/15=2/15, this gives

    H₁(B(t)) ≥ (m+l t)/3 + (1−t)²/15.

(The pointwise inequality extends to a vanishing denominator by continuity.)
For s in [15/16,1], use this lower bound. Clearing positive denominators,
the comparison is exactly the nonnegativity of

    [5K(mK+lN)+(K−N)²]⁴ − 9375 K⁴ D³.

The replay computes the polynomial in x=1−s, substitutes x=y/16, and
verifies its Bernstein coefficients on y in [0,1]: the first two are
zero and all remaining coefficients are positive, for both values of m.
To check the conversion, for power coefficients p_i the k-th Bernstein
coefficient of a degree-d polynomial is Σ_{i≤k} p_i binom(k,i)/binom(d,i).
The code multiplies by a common positive integer before checking signs.

For the complementary interval s in [0,15/16], write u for the
absolute coordinate on the one-dimensional axis, uniform on [0,1].
Then W=u² for l=1 and W=1−u² for l=2. The integrand is a concave
function of z=u² in both cases. On an equally spaced grid in u, the chord
in z lies below it. Its exact average over u in [a/N,(a+1)/N] is the
weighted average of its two endpoint heights, with weights
(3a+2)/(6a+3) and (3a+1)/(6a+3), respectively. The code rounds each endpoint
square root and weighted average downward with integer arithmetic
(scale 10⁹). It thus computes a rigorous lower bound, including at t=0.

On each s-interval [a,b], compare this lower bound at a with d(t(b)),
using only integer fourth-power comparisons. The monotonicities give
the desired inequality throughout a passing interval, not just at
grid points. Bisect any unpassed interval; the verified leaves partition
the entire complementary interval. At grid size 64 the two trees
have 1,303 and 584 leaves. A finer 128 grid separately reproduced
coverage with 1,297 and 582 leaves.

Run `node axisymmetric3.mjs`. Nothing is assumed about quadrature error,
floating-point estimates, or sampling density. The geometric input is
the ordinary real-sphere distribution and moments; the integer
certificate is not a Lean proof. Next target: two-parameter full-rank
all-distinct spectra, using the same supporting-hyperplane
parametrization plus a validated spherical integral.

# Referee pass: short large-dimension cover and all equality cases

This follow-up strengthens the [computer-assisted Hardy upper proof](ALL-DIMENSIONS.md), not the separate lower inequality. It removes the need for separate finite checks in dimensions 33–36, proves strictness of the comparison away from scalar spectra in all dimensions n≥3, and records a quantitative gap for the concentrated region. No full Lean replay or independent external referee review is claimed.

## The dimension bridge is already in the tail constraints

For the normalized tail of B, Cauchy–Schwarz gives q²≥1/(n−1). In dimensions 33–36 this implies q>1/6. On that restricted strip, the very same split-tail comparison closes with the larger radial factor F₃₃. For n≥37 use the full interval q∈[0,1] and factor F₃₇. Both factors are computed from the exact odd-dimensional recurrence in the proof.

The renewed directed checks actually certify

    (5001/5000) · |tr(AᵀB)|/n < H₄(A) H₁(B)

for nonzero inputs whenever n≥33 and m=max βᵢ≥1/4. In the middle strip the verifier enforces this by multiplying the fourth-power numerator by 5001⁴ and the denominator by 5000⁴. The high-spike checker enforces exactly the same strict factor. The strict inequality is only asserted on this restricted large-dimensional region.

- Full middle strip with F₃₇: 296 accepted, five infeasible, depth 18.
- Middle strip q≥1/6 with F₃₃: 170 accepted, four infeasible, depth 12.
- High spike: 203,000 coarse boxes, 247 refined into 24,700 fine boxes, none unresolved.

The original finite dimension 33–36 results remain as a redundant cross-check, not an input to the shortened proof.

## Equality for every n≥3

For either matrix zero, equality is trivial. For both nonzero, equality in the **signed** upper inequality is attained exactly when B is a positive multiple of an orthogonal matrix and A is a positive scalar multiple of B. For the absolute-value version, the scalar relating A to B may have either sign.

Indeed, in dimensions 7–32 the pinned-envelope verifier has strictly positive lower-minus-upper margin on every accepted exterior leaf ([recorded minima](pinned-envelope-7-32.json)); the other cases in those dimensions lie below the corresponding stable-rank threshold. In dimensions n≥33 the strict middle/high-spike check excludes m≥1/4 from equality.

It remains to inspect the stable-rank proofs. Write q₀=1/n and s_B=Σβᵢ². The [gamma lower envelope](GAMMA-ENVELOPE.md) gives log(H₁(B)/r_B)≥log J(1/s_B)−log J(n). When s_B>q₀, this is **strictly larger** than −(s_B−q₀)/4: the digamma integral used to bound the derivative has tanh(t/4)<t/4 for every t>0. The rest of the stable-rank proof bounds the H₄ dual by r_B exp(−(s_B−q₀)/4), so the comparison is strict. Thus equality requires s_B=q₀, which forces all βᵢ equal. For such B, H₁(B)=r_B. Frobenius Cauchy–Schwarz and H₄(A)≥r_A yield the upper inequality; equality in Frobenius Cauchy–Schwarz forces A proportional to B with the stated sign. The resulting A also has equal singular values, so it attains equality. The four smallest dimensions have a separate strictness argument below.

## Dimensions 3–6: strictness without changing the certificates

Write `d` for the dual of the diagonal H₄ norm under the normalized trace pairing. Work on the affine section where the first singular value of B is one. On this section, `d` is strictly convex. To see this, suppose that equality holds in the convexity inequality for a nontrivial convex combination of nonzero vectors. A unit H₄ norming vector for the combination exists by compactness; it must norm every positively weighted vector in the combination. Dividing each of those vectors by its own dual norm makes each a supporting functional for the same unit H₄ vector. Since H₄ is differentiable away from zero (it is the fourth root of a positive quartic), that supporting functional is unique. The vectors are therefore positive multiples of one another. Their common first coordinate forces them to coincide.

**Exterior.** In each accepted closed cube, every vertex has H₁−d at least the positive interpolation allowance e used in that cube. The multilinear interpolant I therefore satisfies `IH₁−Id ≥ e` and the curvature/endpoint bound gives `H₁ ≥ IH₁−e`. At a point other than a vertex, the interpolation weights include at least two distinct vertices with positive weights. Strict convexity gives `d < Id ≤ H₁` there. At a vertex the certified margin is already positive. This argument works on cube faces as well. The finitely many accepted closed cubes together with the closed scalar corner contain the strictly ordered region; by closedness they also contain its closure. No strict inequality is inferred merely by taking a limit.

**Scalar corner.** For normalized nonconstant singular values B=(1,b₂,…,bₙ), the squared spherical weights Wᵢ are all positive almost surely. The weighted variance of the bᵢ is then positive, and the sum of their weighted RMS and weighted mean is strictly less than 2. Consequently the weighted RMS minus the weighted mean is strictly larger than half the weighted variance. Taking expectations gives strictness in exactly the lower bound used by each corner certificate:
\[
 H_1(B)> \frac1n\sum_i b_i+
             \frac{1}{2n(n+2)}\sum_{i<j}(b_i-b_j)^2.
\]
The verified corner polynomial only needs to compare this latter expression non-strictly with `d(B)`, as it already does. Thus H₁(B)>d(B) for every nonconstant B in the corner as well.

This finishes strictness outside equal singular values in n=3–6 using the unchanged [dimension 3](DIMENSION-3.md), [dimension 4](DIMENSION-4.md), [dimension 5](DIMENSION-5.md), and [dimension 6](DIMENSION-6.md) certificates. The equal-singular-value case and the characterization of A are the same as above. This is an analytic addition to the computer-assisted proof, not a new full Lean check.

Replay `node research/hardy-matrix-upper/middle-strip.mjs` and `node research/hardy-matrix-upper/high-spike-guardrail.mjs`. The only floating point in the middle proof suggests rational probe weights; all acceptance, including the new strict margin, is directed integer arithmetic.

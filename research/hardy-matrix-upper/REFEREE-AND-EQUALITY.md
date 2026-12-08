# Referee pass: short large-dimension cover and equality

This follow-up strengthens the [computer-assisted Hardy upper proof](ALL-DIMENSIONS.md), not the separate lower inequality. It removes the need for separate finite checks in dimensions 33–36, proves strictness of the comparison away from scalar spectra for n≥7, and records a quantitative gap for the concentrated region. No full Lean replay or independent external referee review is claimed.

## The dimension bridge is already in the tail constraints

For the normalized tail of B, Cauchy–Schwarz gives q²≥1/(n−1). In dimensions 33–36 this implies q>1/6. On that restricted strip, the very same split-tail comparison closes with the larger radial factor F₃₃. For n≥37 use the full interval q∈[0,1] and factor F₃₇. Both factors are computed from the exact odd-dimensional recurrence in the proof.

The renewed directed checks actually certify

    (5001/5000) · |tr(AᵀB)|/n < H₄(A) H₁(B)

for nonzero inputs whenever n≥33 and m=max βᵢ≥1/4. In the middle strip the verifier enforces this by multiplying the fourth-power numerator by 5001⁴ and the denominator by 5000⁴. The high-spike checker enforces exactly the same strict factor. The strict inequality is only asserted on this restricted large-dimensional region.

- Full middle strip with F₃₇: 296 accepted, five infeasible, depth 18.
- Middle strip q≥1/6 with F₃₃: 170 accepted, four infeasible, depth 12.
- High spike: 203,000 coarse boxes, 247 refined into 24,700 fine boxes, none unresolved.

The original finite dimension 33–36 results remain as a redundant cross-check, not an input to the shortened proof.

## Equality for n≥7

For either matrix zero, equality is trivial. For both nonzero, equality in the **signed** upper inequality is attained exactly when B is a positive multiple of an orthogonal matrix and A is a positive scalar multiple of B. For the absolute-value version, the scalar relating A to B may have either sign.

Indeed, in dimensions 7–32 the pinned-envelope verifier has strictly positive lower-minus-upper margin on every accepted exterior leaf ([recorded minima](pinned-envelope-7-32.json)); the other cases in those dimensions lie below the corresponding stable-rank threshold. In dimensions n≥33 the strict middle/high-spike check excludes m≥1/4 from equality.

It remains to inspect the stable-rank proofs. Write q₀=1/n and s_B=Σβᵢ². The [gamma lower envelope](GAMMA-ENVELOPE.md) gives log(H₁(B)/r_B)≥log J(1/s_B)−log J(n). When s_B>q₀, this is **strictly larger** than −(s_B−q₀)/4: the digamma integral used to bound the derivative has tanh(t/4)<t/4 for every t>0. The rest of the stable-rank proof bounds the H₄ dual by r_B exp(−(s_B−q₀)/4), so the comparison is strict. Thus equality requires s_B=q₀, which forces all βᵢ equal. For such B, H₁(B)=r_B. Frobenius Cauchy–Schwarz and H₄(A)≥r_A yield the upper inequality; equality in Frobenius Cauchy–Schwarz forces A proportional to B with the stated sign. The resulting A also has equal singular values, so it attains equality. This equality audit does not classify the cases n=3–6.

Replay `node research/hardy-matrix-upper/middle-strip.mjs` and `node research/hardy-matrix-upper/high-spike-guardrail.mjs`. The only floating point in the middle proof suggests rational probe weights; all acceptance, including the new strict margin, is directed integer arithmetic.

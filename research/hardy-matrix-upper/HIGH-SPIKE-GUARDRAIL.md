# One-spike guardrail for the Hardy upper inequality

**Result.** In every real dimension n≥3, Kovalev's [upper (6.6)](https://arxiv.org/html/2607.17373v1#S6) holds whenever the largest squared singular value of the H₁ operand B carries at least **797/1000** of its squared Frobenius norm. This covers arbitrarily large ordinary rank and complements the earlier diffuse-spectrum bounds. It is not the full conjecture. For n≥120, a remaining counterexample must have its largest energy share strictly between 1/3 and 797/1000, since stable rank ≥3 is already excluded there.

## 1. Separate the dominant coordinate

By trace alignment and homogeneity, take diagonal nonnegative lists a,b of squared mass one, with b₁²=m the largest share. Let x=a₁². Cauchy–Schwarz on the off-spike coordinates gives

    ⟨a,b⟩ ≤ √(mx)+√((1−m)(1−x)).

In Gaussian coordinates the H₄ denominator is (1+2Σ a_i⁴)^(1/4), at least (1+2x²)^(1/4). In the H₁ denominator let G_i be independent standard real Gaussians. If m<1, express the tail weights as (1−m) times probabilities and apply concavity of the square root, conditional on the Gaussian samples. After expectation this gives

    E √(Σ b_i² G_i²) ≥ E √(m G₁²+(1−m)G₂²)
                       = √(π/2) E √(m W+(1−m)(1−W)),

where W has Beta(1/2,1/2) law from the uniform angle in dimension two. The endpoint m=1 gives the same expression directly. This is a lower bound for the denominator; it does not impose a rank cap on either operand.

For n≥33 the Gaussian-to-spherical multiplier F_n from [rank compression](README.md) is ≤F₃₃. We use its exact formula from E|G₃|=2√(2/π) and E|G_(j+2)|/E|G_j|=(j+1)/j. The lower Archimedean bound 333/106<π is used for both the upper bound on F₃₃⁴ and the lower bound on the fourth power of the angular denominator. The range n≤32 uses the earlier [exact full comparisons](PINNED-ENVELOPE-EXACT.md).

## 2. Directed finite check, all dimensions at once

The angular root expectation is a symmetric concave function of m, hence nonincreasing on [1/2,1]; on an interval for m it is enough to lower-bound it at the right endpoint. Set Z=mW+(1−m)(1−W). The law of 1−Z is the same as Z. Expand √(1−Z)=1−Σ_(j≥1)c_j Z^j with c_j=binom(2j,j)/((2j−1)4^j)>0. The coefficients sum to one. For 0≤Z≤1, after 40 terms the residual expectation is bounded above by (1−Σ_(j≤40)c_j)E Z^41, also valid at m=1. The exact mixed beta moments give

    E Z^j = 4^(−j) Σ_(l=0)^j binom(2l,l) binom(2j−2l,j−l)
                              m^l (1−m)^(j−l).

The replay rounds moments and deficit terms upward in units of 2^(−48). For every parameter box [m₋,m₊]×[x₋,x₊], it bounds the numerator by √(m₊x₊)+√((1−m₋)(1−x₋)) with directed integer square roots, and the fourth-power H₄ denominator below by 1+2x₋². It compares fourth powers by exact cross multiplication. There are 203,000 coarse boxes of width 1/1000 in both parameters; 247 need subdivision into 24,700 width-1/10000 boxes, all accepted. No floating-point quadrature or floating comparison enters acceptance.

Replay: `node research/hardy-matrix-upper/high-spike-guardrail.mjs`. The method proves a dimension-uniform extreme-spike region using only one tail compression and one fixed finite box check. It does not decide moderately spiky spectra, establish novelty, or supply a Lean proof.

# The pinned Gaussian–gamma bridge, checked in Lean

This file closes the analytic bridge from the [gamma-tail envelope](GAMMA-TAIL-LEAN.md) to the actual pinned half-moment used for Kovalev's [upper Hardy matrix inequality (6.6)](https://arxiv.org/html/2607.17373v1#S6). It does **not** certify the remaining dual upper bound, the box checker, or the full matrix theorem.

Let \(Z_0,Z_i\) be independent standard real Gaussians, let \(m\ge0\) be the pinned weight, and let \(b_i\ge0\) be finitely many tail weights with sum \(S>0\) and square sum \(S\mu\), with \(0<\mu\le B\) and all \(b_i\le B\). Let \(G\) be a gamma variable independent of a fresh standard Gaussian spike, with shape \(S/(2\mu)\) and rate \(1/(2\mu)\). The gamma law matches the mean \(S\) and variance \(2S\mu\) of the original tail \(\sum_i b_i Z_i^2\). Then
\[
  \mathbb E\sqrt{mZ_0^2+G}\ \le\ 
  \mathbb E\sqrt{mZ_0^2+\sum_i b_i Z_i^2}.
\]
Both expectations are finite. Every power \(0<p<1\) has the same direction as an extended nonnegative expectation. The separate product-Laplace lemma retains the quantitative multiplier
\[
 \exp\!\left[-\frac{(2t)^3\sum_i b_i(b_i-\mu)^2}{6(1+2tB)^3}\right],
 \qquad t\ge0.
\]
This is not a claim that this correction factor is the exact finite-\(t\) envelope.

[PinnedMoment.lean](lean/PinnedMoment.lean) applies the log comparison, proves the spike-times-tail product law on both product spaces, and uses the fractional-moment theorem. The gamma coordinate is clamped by \(\max(0,x)\) in the statement to meet pointwise nonnegativity; the code checks that the clamp changes nothing almost surely. For the ordinary real square-root expectations, it proves integrability of the Gaussian square sum first, dominates its square root by one plus the sum, then transfers finiteness to the gamma side using the extended comparison. No integrability assumption was added to the final real theorem.

Build `GammaTail.lean`, `GammaLaplace.lean`, and `FractionalMoment.lean` to local `.olean` files, include their directory in `LEAN_PATH`, then check `PinnedMoment.lean` with warnings as errors. This passed on Lean 4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. All three printouts list only the standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`. The next distinct target is the dual Hardy bound or verifying the finite box certificates, not another proof of the gamma comparison. No external review or priority claim.

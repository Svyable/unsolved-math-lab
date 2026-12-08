# Gaussian-to-spherical normalization, Lean checked

For the [real Hardy upper inequality (6.6)](https://arxiv.org/html/2607.17373v1#S6), this closes the analytic bridge between the independent coordinate Gaussian bounds and the spherical Hardy norms. The result is classical analysis; this file is a verification contribution, not a priority claim.

In [Polar.lean](lean/Polar.lean), `stdGaussian_norm_map_pow` proves the following for every natural degree k in a positive finite dimension n and every continuous real linear map A:
```
E ‖AG‖^k = E ‖AU‖^k · 2^(k/2) Γ((n+k)/2)/Γ(n/2).
```
Here G is Mathlib's actual standard Gaussian on Euclidean space, and U is the normalized angular measure obtained from Haar measure. Both sides are integrable for these observables. `integral_gaussian_pi_to_euclidean` matches G to the product of n standard real coordinate laws used by the half-moment comparison. In particular `stdGaussian_radius_mean` gives the exact chi mean and `stdGaussian_radius_four` gives n(n+2).

The proof establishes the product density on measurable rectangles by finite Fubini, transports it to the Euclidean norm using Mathlib's volume-preserving coordinate equivalence, applies the polar Haar factorization, and cancels the radial normalizer with the constant observable 1. The Gamma integral supplies the exact remaining factor. It does not assume the radial law or independence of radius and angle as an added hypothesis.

For k=1 and k=4 this justifies the angular-to-Gaussian factors in the existing rank-compression argument. Combine the radius formulas with the [independently checked Gamma-factor comparison](RADIAL-FACTOR-LEAN.md). The full matrix theorem, including the singular-value/alignment bridge and exact continuous-box cover, is not yet kernel checked or externally reviewed.

Verified with Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and warnings as errors. The source prints 16 axiom audits, all confined to `propext`, `Classical.choice`, and `Quot.sound`. Replay in a project with that Mathlib pin using `lake env lean -DwarningAsError=true research/hardy-matrix-upper/lean/Polar.lean`.

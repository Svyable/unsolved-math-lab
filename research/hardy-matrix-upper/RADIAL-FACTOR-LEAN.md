# Hardy radial normalization arithmetic in Lean

For the [real upper Hardy inequality](https://arxiv.org/html/2607.17373v1#S6), the existing Gaussian/spherical change of variables produces the scalar factor
```
F_n = (n(n+2))^(1/4) E|G_n| / n.
```
Using the classical chi moment, its fourth power is
```
A_n = 4(n+2)/n^3 * (Gamma((n+1)/2)/Gamma(n/2))^4.
```
This is exactly `HardyRadial.gammaFactor` for positive integer n. The new [Lean file](lean/RadialFactor.lean) verifies, for this explicit expression, the limit one, the recurrence, and monotonicity across both parity classes:
```
A_(n+2) = ((n+4)(n+1)^4 / (n(n+2)^4)) A_n      (n >= 2)
A_(n+1) < A_n                                 (n >= 2)
A_2 = pi^2/8,        A_3 = 320/(27 pi^2).
```
These are the dimension comparisons and base values the spectral certificates need. In particular it is not necessary to assume that the odd and even subsequences can be interleaved on the basis of the two-step recurrence alone.

## Two small arguments

For x > 0, midpoint log-convexity and the Gamma recurrence give
```
 x/(x+1/2) <= (Gamma(x+1/2)/Gamma(x))^2 / x <= 1.
```
The upper estimate uses the midpoint of x and x+1. The lower estimate uses the midpoint of x+1/2 and x+3/2 and then rewrites the endpoints by the recurrence. The squeeze supplies the required limit without an asymptotic expansion or a Gaussian variance calculation.

Writing r_n=A_(n+2)/A_n, a finite polynomial calculation after shifting n by 2 proves 0 < r_n < 1 and r_n < r_(n+1). The adjacent quotient q_n=A_n/A_(n+1) therefore satisfies q_(n+2)<q_n and tends to 1. If q_n were at most 1, the later same-parity terms would stay below q_(n+2)<1, contradicting the limit. Lean checks this argument for any positive sequence with that recurrence and limit one.

## Verification boundary

Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, using warnings as errors. All five reported results use only `propext`, `Classical.choice`, `Quot.sound`. The product Gaussian to polar/spherical measure identity, the identification of the radial mean with the chi moment, and the box evaluator are not covered here. The relevant next Mathlib interface for the measure step is `MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd` in `Mathlib/MeasureTheory/Constructions/HaarToSphere.lean`. No full kernel-certified matrix theorem, external review, or priority claim.

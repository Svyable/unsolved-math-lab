# A boundary-renewal inverse theorem for the Sidon smoothing bound

This is a necessary condition for *actual Sidon sets* to attain the
coefficient in [Umaru's exact upper bound](https://github.com/hhmm-umr/finite-sidon-upper-bound/tree/d0fed5e).
It uses equality stability in his boxcar proof. It is not a new upper
bound and does not prove such sequences of sets exist.

## Statement

Suppose a sequence of Sidon sets A_N contained in [1,N] satisfies

    |A_N| = √N + (2√2/3 + o(1)) N^(1/4).

Set M=floor(√2 N^(3/4)), k=|A_N|, and let U be Umaru's uniform renewal
function, extended by zero for negative arguments and with U(0)=1.
The two empirical measures from the two ends,

    μ_N^L = (N/(kM)) Σ_{a in A_N} δ_((a−1)/M),
    μ_N^R = (N/(kM)) Σ_{a in A_N} δ_((N−a)/M),

both converge vaguely on [0,∞) to the same measure ν=(1/2)dU. In
particular, for every fixed t>0, each end contains

    (U(t)/√2 + o(1)) N^(1/4)

points within distance tM. Since U has a jump of size one at zero,
there is a sequence h_N=o(N^(3/4)) such that both end strips of
width h_N contain (1/√2+o(1)) N^(1/4) points. These are two
separate end concentrations, not a claim about the entire interval
at this smaller scale.

## 1. Project onto the exact boundary profile

Use the notation of Umaru's proof: f_r is the indicator of the centered
interval of length r in [0,1], S_r is its sum over atoms at scale M,
w_r is the sum of the two renewal boundary weights minus r, and
the squared norm integrates with 4r dr dx on [0,1]×[0,T],
T=N−1+M. His identities/estimates give

    ⟨S,w⟩ = kM,
    ||S||² ≤ M²+(4/3)(k−1)M+1/3,
    Q := ||w||² ≤ N−1+(2/3)M+o(M).

Also Q/N→1: away from endpoints by LM, the exponential renewal
estimate gives w_r=r+O(2^(−L)) uniformly in r; throughout the
interval w is bounded uniformly, and ∫_0^1 4r³ dr=1. First let N
grow at fixed L and then let L grow. Therefore the coefficient of
the orthogonal projection is kM/Q = (1+o(1))kM/N.

The defect in the projection is nonnegative and bounded by

    ||S − (kM/Q)w||²
       ≤ M²+(4/3)(k−1)M+1/3 − k²M²/(N−1+(2/3)M+o(M)).

At the assumed coefficient the terms of scale N^(5/4) cancel,
making this residual o(N^(5/4)). Indeed after division by
M²N^(−1/4), the coefficient on the right is
4/(3√2) + (2/3)√2 − 2(2√2/3) = 0.

## 2. Invert the interval averages

On a fixed scaled interval x/M in [0,J], the right boundary
contribution to w_r tends uniformly to r, leaving just ψ_r(x/M).
Normalize S by N/(kM) and change variables x=M u.
Since M(kM/N)² has order N^(5/4), the estimate above gives local
weighted L² convergence of μ_N^L * f_r to ψ_r:

    ∫_0^1 4r dr ∫_0^J |(μ_N^L * f_r)(u) − ψ_r(u)|² du → 0.

For every L, the mass μ_N^L([0,L]) is uniformly bounded. For
r in [1/2,3/4], integrating the nonnegative convolution over
[0,L+1] counts every atom in [0,L] with weight r. Average over
these r and use the preceding L² bound and Cauchy–Schwarz.
Thus each subsequence has a further subsequence converging
vaguely to a locally finite measure on [0,∞).

For any such limit μ, test the convolution against smooth compactly
supported functions in u and r. Moving the convolution to the
test function yields a continuous compactly supported integrand
against μ_N^L, because f_r is integrated over an interval with
continuous endpoints. Vague convergence and the L² limit imply
μ*f_r=ψ_r as distributions in u for almost every r>0 (one can use
a countable dense family of test functions). Extend by zero on
u<0 for this assertion. Now ψ_r=ν*f_r: taking the mass of its interval
against ν=(1/2)dU is the difference of the two values of U in
Umaru's definition, with endpoint conventions irrelevant a.e.

Take a sequence of good radii r tending to zero. The normalized
kernels f_r/r are probability interval averages tending to a
point mass at 1/2. Thus their convolutions with μ and ν converge
distributionally to their respective translates by 1/2. They agree,
so μ=ν. Every subsequential limit is the same, which proves vague
convergence. Reflection gives the right-end result.

For t>0, U is continuous at t, so vague convergence on [0,∞)
gives μ_N^L([0,t])→U(t)/2 and likewise at the right end.
Use kM/N∼√2 N^(1/4). Let t tend to zero slowly by a diagonal
choice to get the shrinking strip assertion.

## A concrete consequence in the difference set

Let L_N and R_N be the two shrinking-strip subsets above. Sidon
uniqueness implies that the internal positive differences from L_N
and R_N are disjoint. Together they occupy (1/2+o(1))√N distinct
positive distances in [1,h_N]. All cross pairs L_N×R_N also give
distinct positive distances, occupying (1/2+o(1))√N distances in
[N−1−2h_N,N−1]. In particular h_N≥(1/2−o(1))√N already from the
short-distance count. The strip can shrink on the smoothing scale,
but cannot shrink on the √N scale. These counts do not by themselves
contradict the Sidon constraints.

## What this reduction buys

A strict improvement now follows from ruling out the renewal
boundary profile for any sequence at the current upper coefficient.
It suffices to prove an incompatibility between its two endpoint
concentrations and Sidon difference uniqueness supplemented by
the short-gap deficit estimate from the same proof. Neither the
existence nor the impossibility of the two profiles is proved here.
The new ingredient would be that incompatibility, not more kernel
optimization. This note is a written inverse argument; not Lean-
checked and no historical priority claim.

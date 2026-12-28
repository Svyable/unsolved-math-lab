# Explicit bounds on the intermediate band

**Status.** Written spectral argument with Lean certificates for the trial
forms and for the scalar implications. Bessel phase estimates, Fourier
summation, integration and min–max are external. There is no effective
cutoff uniform up to radius one in this note.

Work in the unit disk minus the closed disk of radius 0 < r < 1 centered
at (d,0), |d| < 1−r. Order the Neumann eigenvalues with multiplicity,
starting at μ₀ = 0. Write h = 1−r, x = √μₖ, and let D(t) count unit disk
frequencies strictly below t. A failure of strict Pólya means
4k ≤ (1−r²)x². In particular x ≥ 2 at a failure with k ≥ 1.

## Index seven

Use the real and imaginary harmonics through order three. Write
R = X²+Y². The two parity blocks are

    even: 1, X, X²−Y², X(X²−3Y²), R
    odd:  Y, XY, Y(3X²−Y²), 2XY(X²−Y²)(3−2R).

At r ≤ 1/4 drop the last odd direction. At r ≥ 1/4 drop the last
even direction. Either choice works at equality. Independence follows
by degree and parity on a nonempty open set. Cross terms vanish by
reflection across the horizontal axis. The quadratic forms in
[the certificate](../../formalization/lean/EccentricPolyaFrontier.lean)
are 30(28 M − (1−r²) E), with integrals divided by π, calculated using
the centered moment formula in [the overview](README.md). Thus positivity
for all nonzero coefficient vectors on the chosen subspace gives
(1−r²)μ₇ < 28 by compactness of the unit coefficient sphere and min–max.

The switch matters even on the concentric control. After projecting R
off constants its normalized Rayleigh quotient times 1−r² is
24(1+r²)/(1−r²), exceeding 28 when 13r² > 1. On the disk, the last
odd direction alone gives negative slack (−1 in the scaled form).
The wrong side of either switch therefore fails somewhere.

[Generation](generate_frontier.py) uses fraction-free symmetric elimination.
For pivot p, preceding pivot q (initially 1), and off-diagonal vector b,
the next block is (pH−bbᵀ)/q. Lean verifies the completed-square
identity by multiplication, with no division in that identity. For the
last pivot the generator uses Bernstein coefficients in d²/(1−r)².
For each radial coefficient it works in 4r or (4r−1)/3 on [0,1].
A negative monomial −b zⁱ becomes b zⁱ⁻¹(1−z) − b zⁱ⁻¹. All final
signs and identities are checked on the closed seam. Reproduce with

    python3 research/eccentric-polya/generate_frontier.py > /tmp/Frontier.lean
    diff -u formalization/lean/EccentricPolyaFrontier.lean /tmp/Frontier.lean

## Index eight

Retain all four odd directions and the first four even directions.
Use the radial direction R for 3r ≤ 1, replacing it by
(X⁴−6X²Y²+Y⁴)(3−2R) for 3r > 1. The [second certificate](../../formalization/lean/EccentricPolyaEight.lean)
uses 210(32 M − (1−r²) E) so all coefficients are integers.
The [generator](generate_eight.py) uses the same elimination and sign
method. The switch is necessary for these two candidate spaces. At
r = 1/4 and d = 3/4 the even block with the fourth harmonic has
negative determinant and hence also fails at some separated placements
by continuity. The radial option fails on centered rings with 7r² > 1.

The independent check uses complex coordinates u=X+iY, v=X−iY.
Only equal exponents survive disk integration. For u^j v^j the normalized
moment on a centered disk of radius a is a^(2j+2)/(j+1).
This compares all 65 distinct upper triangular entries of five input
blocks using a different computation. It does not mechanize integration.

    python3 research/eccentric-polya/generate_eight.py > /tmp/Eight.lean
    diff -u formalization/lean/EccentricPolyaEight.lean /tmp/Eight.lean
    python3 research/eccentric-polya/audit.py

## A numerical disk remainder

We give details to make the constants reproducible. The bound used is

    |4D(t) − t² − 2t| ≤ 256 max(1,t^(2/3)).                         (1)

The following proof is written, including the analytic estimates behind
the two disk hypotheses in [the Lean cutoff](../../formalization/lean/EccentricPolyaEffective.lean).
For 0 ≤ t ≤ 1 only the zero mode can occur. Take t ≥ 1 and set

    F(u) = (√(t²−u²) − u arccos(u/t))/π   (0 ≤ u ≤ t),
    H = t^(1/3),    ε = 1/H.

### From the disk spectrum to rounded actions

For integers 0 ≤ m < t, write nₘ for the strict radial count at order m,
including zero at m = 0. By the derivative phase convention (1.6) and
Theorem 1.10 of [Filonov, Levitin, Polterovich and Sher](https://arxiv.org/abs/2402.06956),

    nₘ = ceil(F(m) − 1/4 + eₘ),    0 ≤ eₘ ≤ 1,
    eₘ ≤ ε when t−m ≥ t^(2/3).

Indeed the phase divided by π is F(m)+1/4+eₘ. The upper correction is
at most (9t²−2m²)/(24π(t²−m²)^(3/2)) by (1.12)–(1.16) of that paper,
as the capped phase is at most the uncapped bound. On the indicated
bulk this is at most (3/8π)t^(−1/2). For the global bound, on the
capped branch the minimum phase is at most its order-zero value
π/4+√(3/2). On the increasing branch the correction decreases
with t, so the same error bound holds. The ceiling excludes equality
at a derivative zero. Orders m ≥ t contribute nothing by the angular
energy bound. The disk count doubles the order sum and subtracts n₀.

### Uniform exponential sum

For any integer j ≥ 1,

    |∑_{0≤m<t} exp(2πi j F(m))| ≤ 16 √(jt).                        (2)

For j > t this follows by counting terms. Otherwise set
α = √(j/t)/4. The derivative of jF increases from −j/2 to 0 with
second derivative at least j/(πt). Remove the preimages of the
closed α-neighborhoods of integers. There are at most j/2+1 such
intervals, each of length at most 2παt/j, accounting for at most
(j/2+1)(2παt/j+1) integer arguments. The remaining at most j/2+1
intervals each have sum of modulus ≤ 1/α. Indeed successive phase
increments in one interval increase within one translate of
[α,1−α]. Telescope the exponentials using
1/(1−exp(2πi v)) = (1+i cot(πv))/2. The endpoint terms cost at
most 1/sin(πα) and the variation at most cot(πα), together ≤ 1/α.
Singleton intervals obey this bound too. Adding gives (2).

### One-sided rounding

Put uₘ = F(m)−1/4. Average ceil(uₘ−s) and ceil(uₘ+ε+s) for
0 ≤ s ≤ ε as lower and upper bounds respectively. In the upper
bound add one per exceptional order with t−m < t^(2/3), at most
2t^(2/3) in total. The mean-zero periodic function
ceil(v)−v−1/2 has Fourier coefficient magnitude 1/(2πj) for
j > 0. Averaging multiplies this by at most min(1,H/(πj)).
The averaged series is absolutely convergent and agrees everywhere
by continuity. By (2), either averaged oscillatory sum costs at most

    (16/π)√t ( ∑_{j≤H} j^(−1/2) + (H/π) ∑_{j>H} j^(−3/2) )
      ≤ (16/π)(2+3/π) √(tH) ≤ 16 t^(2/3).

Here the second sum is ≤ 2/√floor(H) ≤ 3/√H. The mean shift
costs at most (3ε/2)ceil(t) ≤ 3t^(2/3). Thus the undoubled count
differs from ∑(F(m)+1/4) by at most 21t^(2/3).

Extend F by zero past t. Its derivative is increasing with total
variation 1/2. On each unit panel the trapezoid error is bounded by
the derivative variation on that panel (compare each derivative to
the chord slope). Since ∫ F = t²/8, the difference between
2∑F(m)−F(0) and t²/4 is at most 1. The constant terms differ from
t/2 by at most 1/4 after doubling and subtracting order zero, and
|n₀−F(0)−1/4| ≤ 2. These bounds imply (1), with slack.

## Upper end of the window

Restriction to the two pieces preserves mass and energy. Consequently
D(x) ≤ k+D(rx) by strict Neumann bracketing. At a violation use (1)
at x and rx, bounding both errors by 256x^(2/3). This gives

    2hx ≤ 512x^(2/3),   so    h x^(1/3) ≤ 256.

Since 4k ≤ 2hx², it follows that k h⁵ ≤ 256⁶/2 = 2⁴⁷. In particular,
on **any specified radius band r ≤ 1−η**, with 0 < η < 1, the explicit
cutoff floor(2⁴⁷/η⁵)+1 works independently of the placement.
This is very large and does not supply a universal numerical cutoff.

## Lower end of the window

In polar coordinates about the hole, let s be the distance to the outer
circle in direction θ and t in direction θ+π. Both lie in [r,2−r].
Since s t = 1−d² and s−t = −2d cos θ, put

    W(θ) = (s−r)(t+r) = 1−d²−r²−2rd cos θ.

The mass weight (s²−r²)/2 is at least r W/2. The angular energy
weight log(s/r) is at most W/(2r²). For a trigonometric polynomial
u of degree at most n,

    ∫ W |u′|² ≤ n(n+1) ∫ W |u|².

Indeed W is a nonnegative linear combination of 1+cos θ and
1−cos θ. For either weight write it as 2g² where g is cos(θ/2)
or sin(θ/2). Integration by parts gives
∫ g²|u′|² = ∫ |(gu)′|² − (1/4)∫ |gu|². The boundary term vanishes
by periodicity of gg′ and |u|². The half-integer Fourier modes of gu
are orthogonal on a full turn and have magnitude at most n+1/2.
This proves the estimate. These angular trials lie in H¹ since r > 0.
Taking n = ceil(k/2) supplies at least k+1 independent directions,
so μₖ ≤ n(n+1)/r³. A violation for k ≥ 7 therefore requires

    4 r³ < k h,   using (k+1)(k+3) < 2k².

Together the tests leave only 4r³/h < k ≤ 2⁴⁷/h⁵. For the fixed
radius band the upper endpoint is effective. The interval still
contains infinitely many geometries and the upper bound degenerates
without a specified η. The earlier [uniform reduction](THIN-RINGS.md)
requires a sharper exponent with controlled constants to give a global
numerical threshold. No proof of the entire remaining interval is claimed.

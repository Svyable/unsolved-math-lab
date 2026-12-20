# A uniform all-frequency result for small eccentric holes

## Statement and status

Let Ω be the open unit disk minus a closed disk of radius r centered at (d,0).
Require 0 < r < 1 and |d| < 1−r. Write μ₀ = 0 ≤ μ₁ ≤ … for the Neumann
eigenvalues, repeated by multiplicity. There exists δ > 0 such that

    0 < r < δ,  |d| < 1−r,  k ≥ 1  imply  (1−r²) μₖ(Ω) < 4k.

In particular the center can approach tangency at an arbitrary rate.
This is a written argument from the disk results cited below. Lean checks
the implication from the analytic inputs in EccentricPolya.smallHole.
The inputs themselves have no formal spectral implementation here.
No effective δ or priority is claimed.

## Uniform tail from one comparison domain

Let D(x) count unit disk frequencies strictly below x, including the zero mode
when x > 0. Fix any 0 < R < 1. The two-term Neumann Weyl law for the disk gives

    4D(x) = x² + 2x + o(x).

See Guo, Jiang, Wang and Yang, [Bessel functions and Weyl's law for balls and
spherical shells](https://arxiv.org/abs/2412.14059). If the cited count uses
≤, squeeze the strict count between the closed counts at x−1/x and x for
x > 1. With ε = (1−R)/2 there is a single C ≥ 0 such that the absolute error
is at most εx+C for every x ≥ 0, by boundedness on the remaining compact interval.

Take x = √μₖ(Ω). Restriction from H¹ of the full disk into the direct sum
on Ω and the removed disk preserves squared norm and energy, since the interface
has area zero. The min–max principle therefore gives D(x) ≤ NΩ(x)+D(rx).
Here NΩ uses strict inequality, so NΩ(x) ≤ k even at multiplicities. Therefore

    4k ≥ 4D(x)−4D(rx)
       ≥ (1−r²)x² + [2(1−r)−ε(1+r)]x − 2C
       ≥ (1−r²)x² + (1−R)x − 2C.

Choose T > 2C/(1−R). A violation of strict Pólya forces x < T and
4k ≤ (1−r²)x² < T² < 4D(T). This leaves k < D(T), a finite set
independent of the placement and radius for all r ≤ R. No asymptotic
on a moving domain or claim about its billiards is needed.

## The finite part for every center

Let λₖ denote the k-th Neumann eigenvalue on the unit disk with λ₀ = 0.
The disk inequality λₖ ≤ 4k follows from Filonov, Levitin, Polterovich
and Sher, [Pólya's conjecture for Euclidean balls](https://arxiv.org/abs/2203.07696),
Corollary 1.6, by approaching an eigenfrequency from below.

Here is an elementary strictness check independent of the count convention.
If λₖ = 4k, disk separation gives J′ₘ(x) = 0 for an integer m ≥ 0
and x = √(4k) > 0. Then Jₘ(x) ≠ 0 by ODE uniqueness. Put
aₙ = xⁿ Jₘ₊ₙ(x)/Jₘ(x). The Bessel recurrences give

    a₀ = 1,  a₁ = m,  aₙ₊₂ = 2(m+n+1)aₙ₊₁ − 4k aₙ.

All terms are integers. The power series gives
|Jₘ₊ₙ(x)| ≤ (x/2)^(m+n) exp(x²/4)/(m+n)!, hence aₙ tends to zero.
Two consecutive zeros propagate back to a₀, a contradiction.
The discrete step is noDecayingRecurrence. Thus λₖ < 4k.

For each of the finitely many positive k < D(T), use the span of the first
k+1 orthonormal disk eigenfunctions, including the constant. On its L² unit
sphere the squared sup norm is at most the sum of the squared sup norms
of these smooth basis functions. Let Mₖ be π times that sum. Restriction
loses at most Mₖ r² in mass and does not increase energy. For Mₖ r² < 1
the restriction is injective, so (1−Mₖ r²) μₖ(Ω) ≤ λₖ by min–max.
For Mₖ r² ≥ 1 the same inequality follows by nonnegativity. The strict
disk margins and the finite number of indices now give one positive δ ≤ R
valid for all centers. This proves the statement.

## A second application for each fixed radius

Assume the strict concentric inequality reported by Dai and Sun
[arXiv:2610.05146](https://arxiv.org/abs/2610.05146). For each 0 < r < 1
the same tail with R = r leaves finitely many indices for all d.
A radial cutoff translation F(X) = X + d(1−|X|)e₁/(1−r) maps the centered
ring to Ω. Extend the cutoff by 1 on the hole and 0 outside the disk.
The perturbation has Lipschitz constant q = |d|/(1−r) < 1, so this is a global
bi-Lipschitz homeomorphism by contraction applied to the inverse equation.
Its singular values lie in [1−q,1+q]. The transported Rayleigh quotient
is bounded by (1+q)²/(1−q)⁴ times the original one. This tends to 1.
The finite strict margins therefore persist for all sufficiently small |d|
at this radius. This application depends on the concentric result.
The small-hole proof above is independent of that preprint.

## Remaining scope

The unresolved parameters are away from the small-hole or small-displacement
regimes. The index cutoff deteriorates as R approaches 1. Neither formal
transfer proves the full eccentric conjecture. A disk count difference alone
also loses modes at small x, for instance when both disk counts equal one.

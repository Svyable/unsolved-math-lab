# Exact strip certificates for the eccentric Neumann reduction

The target is (1−r²) μ_k < 4k on the unit disk minus a closed disk of
radius 0 < r < 1 centered at (d,0), |d| < 1−r. The zero mode is indexed
by 0 and multiplicities count. This covers the remaining numerical part
of the [moving-energy schedule](WINDOWS.md) for 10 ≤ k ≤ 300.

## Lean boundary

* `EccentricPolya.Trial.allTiles` certifies all seven closed strips.
  No external hypotheses. The two children of each join must agree on
  the same displacement endpoint. A leaf requires a strict lower form
  on more than k trial directions, summed over both reflection parities.
* `EccentricPolya.Trial.through300` composes that theorem with
  `Miller.through300`. The old per-strip trial hypothesis is gone.
  The remaining inputs are the analytic [disk law](MILLER.md), angular
  estimate, Neumann bracketing and a general variational implication
  for arbitrary trial blocks. This is a conditional spectral theorem.
  It does not supply a radius-independent numerical cutoff.
* The bound is stated for |d| ≤ 1−r with these inputs. The geometric
  interpretation below is for strictly separated circles only.

## Construction

Use Q = 100000 and q = 2Q. The exact strips and displacement intervals
are in [EccentricPolyaClosed.lean](../../formalization/lean/EccentricPolyaClosed.lean).
Integers l,h,a,b encode l ≤ Qr ≤ h and a ≤ Q|d| ≤ b.
Set c = a+b, R₊ = 2h+b−a, R₋ = 2l+a−b. Reflect across the vertical
axis if needed. The fixed disks centered at c/q with radii R₋/q and
R₊/q enclose the moving hole from inside and outside respectively.
The two distance inequalities are proved in `stripBound`.

Use the even and odd modes (z^i z̄^j + z^j z̄^i)/√2 and
(z^i z̄^j − z^j z̄^i)/(i√2), where the i in the denominator is the
imaginary unit. They are real, and cross terms vanish by reflection
in the real axis. The odd block omits angular order zero.
At k=79 use orders through 30 and radial powers 0,1,2. Otherwise use
orders through ceil(k/2) and radial powers 0,1. The integer lists in
w.json give linear combinations of these modes. They are untrusted.

## Why the matrix is a lower form (written analytic interpretation)

Normalize area by π. For trial u, subtract the big disk's mass from
the unit disk's mass and subtract the small disk's energy from the
unit disk's energy. Call these M and E. Extra mass outside the unit
disk weakens the estimate safely. The small disk lies inside the hole.
Thus 4k M − (1−l²/Q²) E bounds 4k mass − (1−r²) energy from below.

The normalized moment of z^i z̄^j on the disk (c/q,R/q) is

    q^(-i-j-2) sum_t binom(i,t) binom(j,t) c^(i+j-2t) R^(2t+2)/(t+1).

Expand about the disk center and integrate equal powers. The checker
uses scale den·q^70, where den is lcm(1,…,71). The initial term is
den·q^(68-i-j) c^(i+j) R². Consecutive terms have ratio
(i−t)(j−t)R²/((t+1)(t+2)c²). Every scaled term is integral by the
binomial formula and the bound i+j ≤ 68. Validity forces c > 0.
The energy entry between monomials (a,b) and (x,y) uses the moment
(a+y−1,b+x−1) with factor 2(ax+by). Whenever an index would be
negative this factor vanishes. The final scale includes another q².
The parity sum or difference is exactly the real mode Gram entry.

The linear algebra is checked on this explicit integer formula.
Identification with integrals, the integration argument for the
recurrence, orthogonality, and the passage from a positive trial
space to an eigenvalue bound are the mathematical content left in
`Variational`. Positivity gives independence, and compactness of a
finite-dimensional unit sphere gives strictness in min–max.

## Kernel checks

For each block of n proposed vectors the checker recomputes the Gram
rows, then every projected entry A_ij. It proves
n |A_ij − T δ_ij| < T, with T = den·q^72·2^44.
The factor 2^44 is from the search normalization. Signed integers
are pairs of natural numbers representing their difference. The same
offset is added to both components to avoid repeated low bits in
kernel reduction. The checker uses exact arithmetic throughout.
`checkSound` proves strict positivity by summing nonnegative
multiples of (x_i+x_j)² and (x_i−x_j)², with a strictly positive term
on the diagonal for any nonzero vector.

The candidate search used floating point eigenvectors, rounded after
rescaling. Only the archived integers are needed. The CI script
`verify_strips.sh` runs after the Miller build in the pinned mathlib
checkout. It generates the Lean data, compiles each module, replays
each with leanchecker, and checks the final declarations. Removing a
vector or shifting one shared endpoint must break compilation.

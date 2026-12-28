# Strict variational Pólya bounds on eccentric rings

Remove a closed disk of radius r and center (d,0) from the open unit disk.
Write h = 1−r and assume 0 < r and |d| < h. There is no lower bound
on the clearance h−|d|. Tangency itself is excluded.

`EccentricPolya.Ring.polyaPrefix` and `extendedPrefix` prove
(1−r²) μₖ < 4k for k ≥ 1 in the following respective ranges

    h ≤ 1/8,           64 k h ≤ 1+r
    h ≤ 1/332200000,   4 k (380000000)² h⁵ ≤ 1+r.

At h ≤ 1/1100000000, `thinPrefix` now covers all indices from 1
through 5576558169210353185595567867. The bound grows as h decreases.
The signed offset and radius assumptions guarantee the existence of
the chart via `coordinates`. The result holds for every such chart.

`Coordinates.tightHeight` keeps the factor 1+a² in the height estimate
and bounds (1+a)/(1+a²) by 1.2072. The resulting height bound is
1.208 h (1−a). Thus `tightWindow` can run the partition proof at
b = 151 h / 500 while keeping the true area. Angular trials handle
the transition to 8 b x ≥ 1. The gain is x/2048 for all x > 0 with
380000000 h³ x ≤ 1 when h ≤ 1/332200000. `tightBarrier` lowers
the frequency by 1/8192 to get strictness.

`Coordinates.mu` is the infimum of y² over y > 0 for which the strict
variational count exceeds k. This counts dimensions starting at index
zero. `allLevels` supplies witnesses for every k when h ≤ 1/8,
`monoMu` gives monotonicity and `constantZero` proves μ₀ = 0.
At x = √(4k/(1−r²)), `belowBarrier` constructs a count exceeding k
already at x−1/2048, giving μₖ ≤ (x−1/2048)².

For every x > 0, `fullWindow` produces n independent trials with

    4n ≥ (1−r²)x² + x/512

provided h ≤ 1/1100000000 and 43333222400 h³ x ≤ 1. It also works
when h ≤ 1/8 and hx ≤ 1/4. The earlier `neumannSurplus` remains available.

## Counting convention

The plane is ℂ with its Euclidean metric. `Ring.domain` uses the actual
two distance inequalities. `Coordinates` contains the Möbius parameters,
period, orientation and bijection of the half-open strip with that domain.
`coordinates` constructs it from the two geometric inequalities alone.
The estimate works for every such choice.

`Coordinates.Negative` quantifies over functions on the physical plane
restricted to the domain via the bijection. Their pullbacks have matching
periodic traces, continuous representatives, absolutely continuous
horizontal and vertical slices, square integrable derivatives and finite
mass. Neither circle has a prescribed trace. `Coordinates.count` takes
the supremum of dimensions of these strictly negative spaces. This is a
regular trial class sufficient for a lower bound. No upper bound by
this restricted count is used.

The final theorem transfers these spaces to `Coordinates.neumannIndex`,
the H¹ variational definition in this chart. Its slice requirements hold
almost everywhere. Both derivative fields are jointly measurable up to
null sets. `Coordinates.injectTrials` proves injectivity of the linear
map into real functions on the open physical domain. If a combination
vanished throughout the interior, the mass term would vanish and the
kinetic integral could not be negative.

`Coordinates.conformal` exhibits the two partial derivatives as i v
and v with v nonzero. The area Jacobian J is |v|². Thus in these
coordinates the Euclidean Dirichlet form minus x² times mass is

    ∫∫ ((|∂ᵧU|²+|∂ₜU|²)/J − x² U²) J dt dy.

`Coordinates.energyEq` proves equality with the cylinder form, and
`Coordinates.transfer` uses the actual inverse map to transport the
linear synthesis. The result is a variational lower bound. Identification
with a separately constructed self-adjoint operator or its ordered list
of eigenvalues is outside this development.

## How the count is obtained

* `Coordinates.wideArc` bounds the conformal scale near angle π.
  `angularTrials` keeps the constant transverse mode on this arc.
  Taking the better of these trials and the global constant function
  gives `lowSurplus` with gain x/26 for hx ≤ 1/4 and h ≤ 1/8.
* `Shoot.shiftedCap` generalizes the nodal trace argument to energy E.
  The reference scale stays positive even if q+E changes sign.
  `Shoot.layer` compares each shifted physical count with a subset of
  one fixed family of transverse Neumann modes.
* `Shoot.slice` uses Fubini and the quarter-circle identity to integrate
  the action in `physicalQuarter`. `Shoot.highFamily` bounds the number
  of active transverse modes by 2X. The s-end loss is at most one per mode.
* `Shoot.rowEq` diagonalizes the vertical energy and horizontal kinetic
  term for arbitrary coefficient vectors. `Box.products` proves the
  slice regularity and full energy formula. `Box.separation` assembles
  the transverse and longitudinal dimensions. The small-X proof uses
  `Shoot.cosineFamily`, including the constant mode.
* `Rectangle.shortMixed` uses the first transverse contribution for
  X ≤ 1/2 and the sixth bound above it. This allows cells of scaled
  length 512 to 520. `Box.shortMixed` constructs the actual space under the uniform band
  and affine minorant conditions. `Box.joinTest` checks continuity and
  the horizontal primitive identity across a cut. `Box.glue` adds
  dimensions and proves strict negativity on the direct sum.
* `Ring.approximate` applies the second-order Taylor control uniformly
  to every cell. `Ring.pay` handles both retained and discarded cells.
  In the latter case there are zero trial columns.
* `Ring.mean` and `Ring.squareMean` integrate the Poisson kernel and its
  square by explicit primitives. `Ring.perimeter` and `Ring.total` give
  the full weighted outer length and area. `Ring.globalSpace` sums the
  actual spaces and yields the stronger estimate before absorbing the error

      4n ≥ (1−Bh²+1/(32hx)) (1−r²)x² − 2πx/184.

Here B = 338540800. The high-frequency argument starts at 8hx ≥ 1,
so the two constructions overlap.

The disk remainder estimate and frequencies outside the stated window
remain separate problems. This result alone does not prove the all-index
eccentric Pólya conjecture.

## What remains at high indices

For any failure, `failureCost` proves that every y > 0 with
4k ≤ (1−r²)y²² must satisfy

    y⁴/1100000000 < h y⁴   or   y < 43333222400 (h y⁴)³.

This is unconditional. The following consequence still needs an estimate
from disk comparison. If at one such y we have

    (1−r²)y²² + 2h y¹¹ ≤ 4k + 2C y⁷,

then h y⁴ ≤ C. Put Y = max((1100000000 C)^(1/4), 43333222400 C³).
The two alternatives force y < Y, hence 2k < C Y¹⁸ and 2 < h Y²².
`uniformDiskRegime` excludes failures outside this box with just that
estimate as spectral input. It removes both the angular estimate and
the partition witness from the earlier conditional argument in
`Thin.uniformRegime`. No numerical disk constant C is claimed.

## Disk estimates and sharper conditional cutoff

`Disk.count` sums strict radial form indices with Neumann boundary
conditions in real polar separation. The angular multiplicities are one
at zero and two otherwise. The radial form uses the weights s for mass
and derivative energy and m²/s for angular energy. Local absolute
continuity is required only away from the singular center.

`radialPin` bounds weighted mass by the squared interval length times
weighted derivative energy when the outer trace vanishes. The proof
applies even to the first interval starting at zero. On a grid of N
equal intervals, `rankBound` gives at most N negative directions for
x² ≤ N² + m². The centrifugal term alone excludes m ≥ x.
Consequences for E(t) = 4 D(t) − t² − 2t include

* `firstBand` and `smallError` give D(t) = 1 on (0,1] and |E(t)| ≤ 4
  on [0,1]. `constantFloor` proves this constant is optimal there.
* `finiteEnvelope` gives |E(t)|¹¹ ≤ (5 × 10³³)¹¹ t⁷ for 1 ≤ t ≤ 10²⁴.
  This crude bound depends on the endpoint.
* `scaledError` uses `boxError` directly for the bounded frequencies.
  When y ≥ 10⁷ the budget y⁷ covers them without increasing the tail
  constant. The finite envelope constant never enters the index cutoff.

`effectiveRegime` proves the strict inequality for all k at least

    ceil(C (380000000 C³)¹⁸ / 2)

under two outstanding hypotheses and C ≥ 1. `TailEstimate` requires
|E(t)|¹¹ ≤ C¹¹ t⁷ for t ≥ 10²⁴. `DiskCut` requires that D(t) is
bounded by the ring index plus D(rt) for t > 0. This second step
requires relating the separated variational count to restriction on
the physical disks. Neither assumption has been discharged.
`limitAtBarrier` takes limits only of polynomial inequalities from
below, avoiding any continuity assumption on the count at a multiple
eigenvalue. `savings` proves a factor greater than 10³⁷ for the real
cutoffs before rounding at the same C.

## A global leading term for the separated count

For every t ≥ 1, the unconditional estimates `Disk.lowerWeyl` and
`Disk.upperWeyl` give

    t² − 28 (√t + 1) t ≤ 4 D(t) ≤ t² + 52 (√t + 1) t.

Thus `Disk.highRelative` bounds |4 D(t) − t²| / t² by 53 / 10¹²
throughout t ≥ 10²⁴. The error in this proof is of order t^(3/2).
It exceeds the boundary scale t and cannot supply `TailEstimate`.

The proof divides the radial variable into N = ceil(√t) intervals of
width δ = 1/N. At the center, N finer weighted pins bound the upper
count and the lower construction uses no trials. On each remaining
interval [a,b] and angular order m, the two comparison frequencies are

    p₋ = √max(0,(at)²−m²) / b
    p₊ = √max(0,(bt)²−m²) / a.

The lower construction glues strict Dirichlet trials with dimension
max(0,ceil(δ p₋ / π)−1). The upper construction uses ceil(δ p₊ / π)
linear constraints from Neumann shooting. This gives the correct
inequalities also at an exact crossing. `Disk.arcSum` compares the
angular sum to a quarter-circle integral. Summing over the radial
intervals telescopes the leading contributions.

## What the restriction argument establishes

`Disk.fullSpace` attains the separated count and `Disk.noLarger`
proves maximality for arbitrary coupled coefficient maps into the
retained modes. The polarization argument in `Channel.annihilator`
starts with a maximal negative subspace in the given family. Pairing
against its basis gives constraints with nonnegative energy on their
common kernel. Otherwise one more strictly negative direction could
be adjoined. `Disk.joint` combines these constraints over all sectors.

`Ring.restrictionRank` constructs an injective trial map on the physical
ring from this kernel. It uses `Restricts`, the remaining analytic step
of producing the physical restriction and inner Fourier coefficients
with the required energy inequality. Neither injectivity nor a spectral
rank estimate for the restriction is assumed. The comparison below
frequency one, including equality, follows from the constant trial.

## Discrete upper-pincer criterion

`Ring.SampleTail` asks for every integer n ≥ 10⁴⁸ that

    (|E(√n)| + 3)¹¹ ≤ C¹¹ (√(n−1))⁷.

`sampleTailEstimate` extends this stronger sampled estimate to the
continuous tail by monotonicity. The three units cover rounding
the squared frequency by at most one and the doubled frequency by at
most two. No continuity of the strict count is used.

`sampledRegime` needs only this sampled estimate for C ≥ 1 and the
analytic restriction at the single frequency √(ceil(B)−1), where
B = 4k/(1−r²). It rounds the inner squared frequency up to ceil(r² B).
The same index threshold `indexCap C` applies. Both the sampled
estimate and the analytic restriction remain unproved, so there is
still no unconditional numerical upper cutoff.

## Logarithmic radial action

For frequency x ≥ 1, `Disk.boundaryScale` proves

    |4 D(x) − x² − 2x| ≤ 20x + 24.

Here D is the separated variational count in DiskCount. The proof uses
no asymptotics, Bessel tables, or Pólya hypothesis. In t = log r the
allowed potential is p² = (x exp t)² − m². The drift f = (p²+m²)/(2p³)
satisfies both f′ ≤ −2pf² and f′ + 4pf² ≤ 1/(x exp t). Consequently

* θ − ∫p − f sin² θ − 1/(x exp t) is nondecreasing,
* θ − ∫p + f cos² θ is nonincreasing.

For the lower count, start at rx = m+1 when enough action remains.
This discards at most one radian of action and costs at most one
more in the correction. For the upper count, the forbidden core
costs zero rank for positive order. Increase x slightly on the
remaining interval to avoid a singular endpoint and absorb the
perturbation in any hypothetical strict violation. Order zero uses
one extra pin. The proof transfers the Sobolev derivative and the
quadratic form in both directions.

Writing A for the radial action, `modeLower`, `modeUpper` and
`zeroUpper` give A − π − 2 ≤ π Nₘ ≤ A + π for m > 0 and the same
lower bound with upper bound A + 2π for m = 0. The angular sum uses
the zero sector once and positive orders twice.

`Ring.lowSamples` pays for every n ≤ 24·10⁹⁴ from the barrier budget
y⁷, including the three rounding units. Thus `farRegime` keeps the
same indexCap C while asking for the sampled estimate only above
that range. This is a bound in terms of y, not a pointwise estimate
with exponent 7/11 in frequency. The linear error still allows
errors as large as the boundary contribution. FarSamples and the
single physical restriction remain hypotheses.

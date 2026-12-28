# A uniform thin-ring trial-space surplus

The endpoint theorem is `EccentricPolya.Ring.neumannSurplus`. Take the unit disk
with a closed disk of radius r and center (d,0) removed. Put h = 1−r,
B = 43910096366862336. Assume

    0 < r,  |d| < h,  h ≤ 2⁻⁴³,
    1 ≤ 8hx,  2048 B h³ x ≤ 1.

There is a real n-dimensional space of physical Neumann form trials at
frequency x with

    4n ≥ (1−r²)x² + x/1024.

All nonzero coefficient vectors have strictly negative energy. There is
no relative clearance constraint. Tangency itself is excluded. The
frequency window is nonempty throughout this thickness range.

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
* `Box.mixed` now constructs the actual space under the uniform band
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

      4n ≥ (1−Bh²+1/(256hx)) (1−r²)x² − 2πx/4096.

The disk remainder estimate and frequencies outside the stated window
remain separate problems. This result alone does not prove the all-index
eccentric Pólya conjecture.

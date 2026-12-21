# From trial matrices to the Neumann inequality

For 10 ≤ k ≤ 300, 0 < r < 1 and |d| < 1−r, take the open unit disk
minus the closed radius-r disk centered at (d,0). Count Neumann modes
from zero, including multiplicity. Reflect the domain across the vertical
axis when d < 0. The target is (1−r²) μ_k < 4k. The abstract result also
allows |d| = 1−r if its hypotheses hold there.

[Analytic.through300](../../formalization/lean/EccentricPolyaAnalytic.lean)
uses the [strip certificates](STRIPS.md) and replaces both the variational
and bracketing implications with the following data. The result is conditional.

## What Lean proves

* `entry_mix` and `expand` interpret signed integer dot products, including
  their truncation convention, and then transport the full quadratic form
  to real linear combinations. The row index in the integer entry belongs
  to the second coefficient list.
* `witness` takes a linear map into k coordinates. Its composite with
  synthesis has a nonzero kernel vector by dimension. Reflection flips
  the odd component, so both mixed terms vanish, even without assuming
  symmetry of the bilinear form. At least one block contributes strictly.
  The strict result excludes a synthesis collision at zero.
* `variational` uses containment of disks to compare mass and energy in
  opposite directions. For each trial u, write M and A for its actual
  mass and energy, M₋ for unit mass less the enclosing disk's mass and
  A₊ for unit energy less the inscribed disk's energy. Then
  M₋ ≤ M, 0 ≤ M and 0 ≤ A ≤ A₊. In particular M₋ can be negative.
  The kernel witness has μ M ≤ A. If 4k ≤ (1−r²) μ, then

      4k M₋ ≤ 4k M ≤ (1−r²) μ M ≤ (1−r²) A ≤ (1−l²/10¹⁰) A₊.

  This contradicts strict positivity. Equality at the endpoints is covered.
* `cut` applies the same kernel argument to the outer disk's strict low
  space, of dimension F(t), with k + F(u) orthogonality constraints.
  A nonzero vector survives when k + F(u) < F(t). If μ ≥ 4t/10⁶, both
  restricted pieces have energy at least 4t/10⁶ times their mass since
  u ≥ r²t. Adding contradicts the strict low-space inequality.

## Remaining mathematical obligations

The Lean types in [Bridge](../../formalization/lean/EccentricPolyaBridge.lean)
are interfaces. Their intended concrete witnesses are as follows.

1. Use real polynomials with disk integrals of products and gradient dot
   products scaled by unit · q² / π. Nested follows by integration of
   nonnegative squares. BasisData requires the two basis matrices from
   the translated monomial moment formula in STRIPS.md, including exact
   integer division, and preservation under reflection in the real axis.
2. For Gap use L² pairings with the first k Neumann modes of the drum.
   The orthogonal complement estimate is the spectral min-max principle.
3. For Split restrict the unit disk modes strictly below 4t/10⁶ to the
   two pieces. Pair these restrictions against the first k drum modes
   and F(u) rescaled hole modes. The circle has area zero, so both
   integrals add. The orthogonal complement bounds use Neumann min-max
   on each piece. The hole eigenvalues scale by r⁻².
4. The disk counting law and the angular bound from the earlier reduction
   are still explicit hypotheses. No concrete spectral realization or
   all-frequency theorem is claimed.

The eccentric Pólya workflow builds the two new modules on the checked-out
commit, runs leanchecker, audits transitive axioms and keeps the altered
vector and missing seam controls from verify_strips.sh.

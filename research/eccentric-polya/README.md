# Eccentric annulus trial spaces

The target is the Neumann inequality (1−r²)μₖ ≤ 4k for all k ≥ 1, counting
multiplicity and μ₀ = 0. Take the unit open disk minus the closed disk of
radius 0 < r < 1 at (d,0), |d| < 1−r. See [Pólya (1961)](https://doi.org/10.1112/plms/s3-11.1.419).
This is a finite trial calculation. No priority claim.

## Formal scope

[Source](../../formalization/lean/EccentricPolya.lean). EccentricPolya.nestedTrials
proves the strict polynomial budgets at indices 1, 2 and 3 for every nonzero
coefficient vector, even allowing equality in the geometric clearance bound.
It uses exact real arithmetic. The variables a,x,b,c multiply 1,X,Y,XY respectively.
Reflection Y ↦ −Y splits the form into two blocks. The odd comparison determinant
after division by 4r² is

    (1−r²)²(1+2r²) + (1−4r²)(2+r²)d².

Below r = 1/2 its minimum occurs at d = 0. Above it, substitute d² = (1−r)²
and factor out (1−r)² to leave 3+2u(1−u), u = r(1−r). At equality both
endpoints agree. The true odd slack adds 2r⁴(1−r²)c² to the comparison form.

## Written bridge to eigenvalues

Divide integrals by π. On a centered disk of radius R the moments of
1, X², Y², X²Y² are R², R⁴/4, R⁴/4, R⁶/24 by polar integration. Odd powers
in either coordinate integrate to zero. Translating X by z gives diskMass24
and diskEnergy2 as 24 times the mass and twice the gradient energy.
Subtract the inner disk. The factor 3 in trial therefore gives exactly
(1−r²)E < 4k M. These polynomials are in H¹ and independent on every nonempty
open set. The quotient attains its maximum on the unit coefficient sphere,
so strictness survives taking the supremum. Neumann min–max gives strict
inequalities at these three indices on the separated domains.

The integration, independence and min–max steps are written mathematics.
No spectral statement at tangency is inferred. The index-four certificate below supplies a fifth direction. No infinite tail follows.

## Fourth positive index

EccentricPolya.fiveModeCertificate adds z(X²−Y²). The translated disk
form uses the centered moment of (X²−Y²)², equal to R⁶/6 after division
by π. The gradient of this extra direction is (2X,−2Y). The even block
is now 3 by 3 and its determinant is 288(1−r²) times pivot. The pivot is
concave in d². At contact its polynomial after removing (1−r)² has
positive coefficients in the basis rʲ(1−r)^(8−j). This yields a strict
budget for all five coefficients together. The same written variational
argument gives the fourth positive index for separated circles.

## Fifth and sixth indices

The whole quadratic space fails the fifth-index budget (see the exact
symbolic obstruction in [PR 217](https://github.com/Svyable/unsolved-math-lab/pull/217)).
Instead add Y(3X²−Y²)(2−X²−Y²) at k = 5, then X(X²−3Y²)(2−X²−Y²) at k = 6.
Use even and odd blocks under Y ↦ −Y, with zero cross terms by symmetry.
The polynomial basis is independent by its leading homogeneous terms.

[Generator](generate.py) computes the matrices of 30(4k M−(1−r²)E)
using disk moments divided by π. The centered even moment of degrees
2i,2j on a disk of radius R is

    R^(2i+2j+2) (2i)! (2j)! / (4^(i+j) i! j! (i+j+1)!).

Odd moments vanish. Translate X by d before subtracting the hole.
The generator uses exact arithmetic. The link from integration to the
matrix entries is external to Lean. Regenerate from the repository root with

    python3 research/eccentric-polya/generate.py > /tmp/trials.lean
    diff -u formalization/lean/EccentricPolyaTrials.lean /tmp/trials.lean

For each leading minor the generator multiplies by a positive power or
the zeroth power of 1−r and expresses the result with nonnegative coefficients
in r, 1−r, d² and (1−r)²−d². It separates a strictly positive term that survives
at both endpoints. Lean checks the identities by ring, then proves positivity
of the full forms by completing squares. The matrix entries are the input
to these theorems. See [formal trials](../../formalization/lean/EccentricPolyaTrials.lean).

## All frequencies

[Small holes at arbitrary centers](SMALL-HOLES.md) gives the written
spectral argument and identifies all external inputs to the
[formal transfer](../../formalization/lean/EccentricPolyaTail.lean).

## Uniform radius reduction

[Thin rings and a global index cutoff](THIN-RINGS.md) gives a written
argument for all sufficiently large indices uniformly over all radii,
and for all positive indices when the hole nearly fills the disk.
[The Lean reduction](../../formalization/lean/EccentricPolyaThin.lean)
checks the implication from explicit analytic estimates. The remaining
intermediate indices and radii are open.

## Intermediate radii

[Radius switches at indices seven and eight and explicit band bounds](INTERMEDIATE.md)
records the two additional trial spaces, their independent moment checks,
the written disk estimate and the hypotheses of the effective Lean cutoff.

## Replay

The [workflow](../../.github/workflows/eccentric-polya.yml) pins Mathlib,
checks the named declarations, audits their axioms, invokes leanchecker
and requires failure after removing imports or changing a mixed coefficient.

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

## Replay

The [workflow](../../.github/workflows/eccentric-polya.yml) pins Mathlib,
compiles the source, audits six declarations, replays the module with
leanchecker and requires failures after a cross-term edit and removal of imports.

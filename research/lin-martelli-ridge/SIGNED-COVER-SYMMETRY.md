# Symplectic sign symmetries of the two genuine hyperbolic double covers

Let X be the [Lin–Martelli closed real-hyperbolic manifold](https://arxiv.org/html/2610.15698v1#S2.SS2). Use the bit convention of [the cover census](COVER-BETTI-SIGN-ORBITS.md) and set U=X/<63>, V=X/<127>. For a symplectic form on either manifold, call a residual colour translation a sign symmetry if it pulls the form back to itself or its negative.

**Result.** The sign symmetry subgroup of any symplectic form on U or V has order at most two. No nonidentity residual colour on V can negate a symplectic form. The only residual colour on U that could negate one is the free class {15,48}. These claims concern the form, not just its cohomology class. They apply in either orientation and do not rule out a form with trivial sign symmetry group.

## A geometric test for the negative sign

An anti-symplectic **isometric involution** of a closed real-hyperbolic four-manifold is free. At a fixed point the +1 and −1 eigenspaces of its differential are both isotropic: on either eigenspace the anti-symplectic identity says the pairing is its own negative. They are complementary, so each has dimension two. Thus any fixed component is a compact totally geodesic Lagrangian surface. Its Riemannian normal bundle is flat: in constant curvature the ambient curvature in two tangent directions annihilates a normal vector, and total geodesy removes the second-fundamental-form terms. On the orientation double cover if necessary, a flat metric oriented rank-two bundle has Euler number zero. But a compatible almost-complex structure identifies the tangent and normal bundles of a Lagrangian, up to orientation and the choice of normal complement. The tangent Euler number on the same cover is strictly negative by Gauss–Bonnet. Contradiction. Closedness is essential here; the argument is not a local obstruction on hyperbolic space.

A class {a,a XOR h} fixes a point on X/<h> iff a or a XOR h fixes a point on X. This follows by lifting the equation for a fixed point, and a colour fixes a point upstairs exactly when it belongs to a vertex colour span. The only nonidentity free colours upstairs are 15,48,63,127. Checking the 31 oriented residual involutions on each cover gives one free class on U and none on V.

## Positive sign and the group bound

The positive sign screen applies the [rank-two local, quotient-sphere, and Todd tests](RANK2-CENSUS.md) to the lift <h,a> of each candidate. The listed representative is the smaller member of its two-element coset. This leaves these possibilities; none is asserted to occur.

| Cover | Could preserve after rank-two screen | Could preserve after the separate [branch-torus test](LB007-ALL-BRANCH-TORI.md) |
|---|---|---|
| U | 15, 26, 64, 79, 86, 89, 90 | 15, 26, 79, 86, 89, 90 |
| V | 15, 26, 37, 48, 63 | 15, 26, 37, 48 |

For the second column of exclusions, the omitted class on each cover is its deck involution over Y=X/<63,64>. A preserved form would make its fixed surfaces symplectic, and descend after the standard local smoothing to a form on Y making its branch locus symplectic, contrary to the branch-torus test. **The group-order result does not depend on that branch-torus argument:** use the larger lists.

An all-positive rank-two residual subgroup must be a triple of nonzero classes in a larger list closed under XOR modulo h. There are three triples on U and two on V. Their lifts are only three rank-three subgroups on X. Each stabilizes a component of a totally geodesic ridge fixed by one member while another member reverses its orientation. Thus it cannot preserve a common symplectic form: the fixed plane of a symplectic involution is symplectic, and another symplectic element commuting with it must preserve the induced orientation. The exact replay gives the ridge and reversing colour for every triple. A mixed-sign subgroup of rank at least two would instead contain at least two distinct negative elements. There is at most one free class available to carry the negative sign, so this is impossible too. Any orientation-reversing colour is automatically excluded, since both signs preserve the orientation of the symplectic square.

Run `node research/lin-martelli-ridge/signed-cover-symmetry.mjs`. The standalone checker reconstructs the exact 600-cell colour data, repeats the relevant rank-two tests (including a Burnside Euler cross-check), verifies the free classes, and emits the five explicit witnesses. The geometric argument is written, not Lean-checked or externally refereed. The four possible positive actions on V all have isolated fixed points; for possible further equivariant work treat their negative-resolution classes separately, rather than retesting the already excluded deck involution. To address unrestricted symplecticity one needs an obstruction independent of colour symmetry, such as a separating hypersurface with a usable Floer obstruction or a calculation on the covers themselves.

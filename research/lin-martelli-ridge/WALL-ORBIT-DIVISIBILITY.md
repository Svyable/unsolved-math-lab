# A four-divisibility obstruction for arbitrary Lin–Martelli wall covers

**Result.** Let X be the genuine closed hyperbolic 128-chamber manifold in
[Lin–Martelli §2.2](https://arxiv.org/html/2610.15698v1#S2.SS2).
If a finite cover makes every lift of every Coxeter wall two-sided, its
degree is divisible by **four**. The cover need not be regular, elementary
abelian, or cut out by facet parities. More quantitatively, in any degree
not divisible by four, **at least 60 distinct base wall components have
some one-sided lift**. There are 160 one-sided base wall components.
The known degree-16 coorientation cover still supplies an upper bound;
this does not settle existence of degree 4, 8, or 12.

## The orientation-orbit lemma

Let two two-sided hyperplanes in the universal cover have images that
are embedded hypersurfaces downstairs, possibly one-sided. For a chamber
meeting both, let H be the subgroup of the ambient fundamental group
stabilizing both hyperplanes. Each hyperplane determines a character on
H recording whether a group element swaps its two sides. Suppose the
pair of characters H → (Z/2)^2 is onto.

For any finite cover, take the action of H on the fiber over the chamber
basepoint. If both hypersurface components have only two-sided lifts,
every sheet stabilizer in H is contained in the kernel of both
characters: a stabilizing wall loop lifts closed and cannot reverse the
sides of the lifted wall. For this claim one can join the chamber
basepoint to a meeting point of the two mirrors and base the two
stabilizer groups along that path. Each H-orbit therefore has size
divisible by four, by the orbit–stabilizer formula. Summing the orbit
sizes proves the asserted degree divisibility. This argument does not
use normality. The same argument works with any number of embedded
walls with independent side characters on a shared stabilizer.

## Exact witness in X

Use the quaternion coordinates, indices 0–119 and seven-bit coloring in
[COORIENTED-RFRS-COVER.md](COORIENTED-RFRS-COVER.md).
Write a word by its successive facet reflections. Let

    A = (1,11,0,10),   B = (10,0,20,50),   C = (1,11,20,50).

All three words have zero color, so they are loops in X. The word A
belongs to both wall stabilizers (types 1 and 10), B to that of type 10,
and C to that of type 1, checked by the star adjacency criterion.
The adjacent identical reflections cancel in AB=C, so B also belongs
to the common stabilizer. The two side characters take A to (1,1)
and B to (0,1); in a star subgroup only the central reflection flips
the corresponding side. These two vectors are independent. This
already proves the degree obstruction.

## From one pair to 60 disjoint pairs

For adjacent facet types i,j, a test for the joint characters to be
onto is that both colors λ_i, λ_j lie in the binary span of the colors
of the common neighbors of i and j. Indeed all their reflections
commute with each central reflection individually, and a word in the
common-neighbor reflections of color λ_i gives, after appending s_i,
a loop in both stabilizers of side vector (1,0). Use λ_j for (0,1).

Over the chamber labeled x, the wall component of type i is indexed
by the coset of x modulo the span of the colors of the closed star
of i. This is the orbit of the chambers along that lift of the
mirror: the full mirror stabilizer in the reflection group is the
subgroup on the closed star. A wall of type i is one-sided exactly
when its central color lies in its neighbors’ color span. Distinct
components are distinguished either by type or by that coset.

The exact replay finds 80 adjacent type pairs passing the joint test,
320 distinct pairs of actual components, and a matching of 60 of those
pairs. It independently checks every matching edge and that its 120
endpoints are all distinct and one-sided downstairs. If the cover degree
is not a multiple of four, the orbit lemma forces a one-sided lift at
one endpoint of each edge, yielding 60 distinct affected components.
The matching is a lower-bound certificate, not an assertion of optimality.

## Reproduce and scope

`node research/lin-martelli-ridge/wall-orbit-divisibility.mjs`.
Geometry and the orbit lemma are a written proof; the coloring,
component counts and finite matching are exact JS, not Lean.
This excludes low-degree and wrong-divisibility wall coorientation
covers, **not** symplectic structures, arbitrary L-space cuts, or
a degree-four coorientation cover.

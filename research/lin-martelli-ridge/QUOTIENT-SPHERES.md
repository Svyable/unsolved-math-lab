# Both rank-three colour actions are nonsymplectic

**Claim.** On the closed 128-cell real-hyperbolic manifold of
[Lin–Martelli §2.2](https://arxiv.org/html/2610.15698v1#S2.SS2), no symplectic
form is invariant under the colour involution 21. In particular neither
of the two rank-three actions surviving the previous linear and
orientability tests is symplectic: both contain that involution.
Together with the previous exhaustive tests, the orientation-preserving
binary colour deck group has no symplectic subgroup of rank at least
three. This is not an obstruction to a noninvariant symplectic form,
an almost complex structure, or the paper's symplectic orbifolds.

## One square-zero sphere

Use the facet and bit numbering of `check.py`. Let $V$ be the seven
dimensional binary colour space, $J=\langle21\rangle$, and $Y=M/J$
with the usual smooth branched-quotient structure. At vertices, the four
incident colours act by independent sign flips. Orientation preservation
rules out odd numbers of flips; no four-fold sum is 21 (certificate).
Thus all nonfree strata are disjoint codimension-two fixed surfaces.
The quotient is smooth in charts $(z,w)\mapsto(z^2,w)$ across their images.

Take the pentagon at ridge (40,102), whose facet colours are (34,40).
Upstairs, the sheets tiled by copies of this pentagon are totally
geodesic. Equivalently, they are components of the fixed locus of
the deck translation $34\mathbin{\mathrm{xor}}40=10$. This description
also proves embeddedness: fixed components are embedded, and passage
from chamber to chamber along a given sheet preserves its ridge type.
Quotienting by $J$, which commutes with this translation, cannot
identify interiors of unrelated sheets except by transporting one
whole component to another. Near a point with nontrivial $J$-stabilizer,
the local model below shows that the image is embedded and smooth.

Let $B$ be the span of $J$ and the two ridge facet colours and $D$
the enlargement by the five side colours (1,17,4,8,20). For the component
with initial chamber label 0, there are $|D|/|B|=8$ pentagons.
The analogous counts for each side and corner use the enlargement of
$B$ by its incident side colours. In total there are 20 edges and 14
vertices. The character $c$x$=(-1)^{\mathrm{popcount}(47\,\&\,x)}$
is trivial on $B$ and minus one on every side colour. It gives a
consistent orientation by reversing the pentagon orientation at each
side-crossing. The component is connected by the definition of $D$,
closed, and has Euler characteristic (8-20+14=2). It is a sphere $T$.

The only nonfree points on the sphere lie over two of its five corner
types: (39,103) and (49,91). At each, the involution is the sum of the
*two side colours*, not either ridge facet colour: it acts by $-I$
on the sheet tangent plane and by $+I$ on the sheet normal plane.
The chart $(z,w)\mapsto(z^2,w)$ then has the sheet $w=0$; the fixed
surface is $z=0$. The flat normal connection on each original sheet
comes from the constant-curvature metric (the Ricci equation and zero
second fundamental form). The action preserves this connection and
has trivial normal isotropy, so the flat normal bundle descends across
the quotient points. Locally this is also seen by taking parallel
normal coordinates before the square map. It follows that $T^2=0$.

## An integral cocycle detects the sphere

Let $K$ be the dual 600-cell 1-skeleton. The replay lists a directed
simple cycle in its induced subgraph on facets with $c=+1$, using
edge (40,102). Give each oriented ridge dual to an edge of this cycle
its signed cycle coefficient; give other ridges coefficient 0. For a
ridge copy over chamber label $x$, multiply this coefficient by
(c$x$). The result is an integer cellular 2-cochain on $Y$:
the only supported ridges have both facet colours in the kernel of
(c), and $J$ is in that kernel too.

For signs, orient the base facets as boundary facets of the chosen
base chamber; orient each ridge so its incidence sign is +1 at the
lower-numbered incident facet and -1 at the other. Transport these
cell orientations by chamber label, which is well-defined because
cell stabilizers act pointwise. On a quotient facet over label $x$,
the signed boundary sum is (c$x$) times the signed incidence sum
of the cycle at the corresponding dual vertex, which is zero.
This directly proves the cocycle assertion without any appeal to
a decomposition of homology into character spaces.

On the eight pentagons of $T$, the orientation changes by exactly
the same character as the cocycle. Thus the absolute pairing is 8.
In particular $[T]\ne0$ over the rationals.

## Adjunction obstruction and scope

The chamber count gives \(\chi$Y$=504\); the signature is zero by the
involution signature formula: the upstairs signature is zero and the
fixed-surface contributions are zero by their flat normal connections.
Thus $b_2^+$Y$=b_2^-$Y$\ge251$; the replay also computes $b_1=36$,
so both equal 287. A non-torsion square-zero sphere forces the
Seiberg–Witten invariants to vanish by the genus-zero case of the
[Kronheimer–Mrowka adjunction inequality](https://doi.org/10.1093/imrn/rnag123).
By Taubes, $Y$ is not symplectic in either orientation. If the involution
preserved a symplectic form upstairs, the symplectic quotient form could
be smoothed in its codimension-two fixed-surface tubes, as in the previous
note, giving a symplectic form on this very $Y$. Contradiction.

As a cross-check, a different ridge (110,111) directly produces an
essential square-zero sphere in the smooth quotient by $H_A$, detected
by character 51 with absolute pairing 4. That latter ridge instead
encounters isolated singularities in the quotient by $H_B$, so the
common intermediate quotient is essential to the uniform proof here.

**Replay:** `node quotient_spheres.mjs`; the integer checks regenerate
the dual adjacency from quaternion coordinates, verify local isotropy
and cell counts, and check the cocycle against every facet boundary.
This is an exact certificate plus a geometric proof, not a Lean checked
theorem or an externally reviewed claim. [Lin–Martelli's Davis
paper](https://arxiv.org/abs/2503.08536) supplies important prior art for
adjunction via geodesic surfaces, while [Remark 0.1 of the orbifold
paper](https://arxiv.org/html/2610.15698v1) concerns local singularities
and a specified class of Spin-c structures. Neither is a claim of
priority for the present certificate. The natural next target is the
remaining rank-two actions, or a genuinely nonequivariant obstruction.

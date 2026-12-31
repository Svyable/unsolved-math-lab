# The two rank-three quotients

**Follow-up:** [Both rank-three symplectic actions are ruled out](QUOTIENT-SPHERES.md)
by the essential square-zero sphere in their common involution quotient.
The calculations below are retained as the preliminary quotient analysis.

This is an internal reduction, not a construction of a symplectic form.
Use the binary colour encoding of the main note and the genuine
real-hyperbolic cover in [Lin–Martelli, §2.2](https://arxiv.org/html/2610.15698v1#S2.SS2).
Let $H_A=\langle21,42,64\rangle$ and $H_B=\langle21,42,79\rangle$.
Here “branch surface” refers to the image of a two-dimensional isotropy
stratum in the quotient.

| Group | Quotient Euler characteristic | Rational $b_1$ | Disjoint genus-2 branch surfaces | Isolated $\mathbb{R}^4/\{\pm1\}$ points |
|---|---:|---:|---:|---:|
| $H_A$ | 36 | 22 | 100 | 0 |
| $H_B$ | 196 | 2 | 20 | 160 |

For **$H_A$** the quotient is a smooth four-manifold in the standard
branched smoothing, with $b_2^+=b_2^-=39$. Existence of an $H_A$-invariant
symplectic form upstairs is equivalent to existence of a symplectic
form on this specified quotient making its 100 branch surfaces
symplectic. For **$H_B$** an invariant form would give a symplectic
resolution with $(\chi,\sigma,b_1)=(356,-160,2)$ and $c_1^2=232$.
It would contain the 20 square-zero symplectic genus-2 surfaces and
160 disjoint symplectic $-2$ spheres. Orient these conclusions by the
hypothetical symplectic form. These are search targets, not obstructions
to arbitrary symplectic forms or existence proofs.

## Cell and surface counts

A chamber face of codimension $d$ has $2^{7-d}$ lifts, each having
stabilizer in the full colour group spanned by the $d$ incident colours.
Intersect that stabilizer with $H$. The orbit count for the face is
$2^{7-d}|H\cap S|/8$. The action fixes each stabilized cell pointwise.
The resulting cell counts in descending dimension are
`16, 960, 3280, 3400, 1100` and `16, 960, 2960, 2600, 780`. Summing with
alternating signs agrees with an independent fixed-set Euler count
using Burnside's formula.

Every vertex stabilizer in either $H$ has order at most two. At a
vertex, a nontrivial stabilizer flips either two or four of the four
normal coordinates. The second case gives an isolated point; counting
its orbits gives zero and 160. With no stabilizer of rank two, branch
surfaces cannot intersect.

For a ridge with incident normals $a,b$, the fixed sheet of $a+b$
over that ridge exists in the $H$-quotient exactly when $a+b\in H$.
Write $S$ for the span of $a,b$ and the five polygon edge-crossing
colours. Polygon components before dividing by $H$ are indexed by
cosets of $S$: crossing an edge adds its colour, while $a,b$ act
trivially on the polygon. The signed ridge test in the main note ensures
that all resulting quotient surfaces are orientable. In the quotient
there are $16|H\cap S|/|S|$ components over this ridge, each with
$|S|/(2|H\cap S|)$ right-angled pentagons. A closed tiled surface of
$n$ pentagons has Euler characteristic $-n/4$, since each edge is
shared by two and each vertex by four polygons. Thus eight pentagons
give genus two. The program finds that case at every branch ridge for
both groups. Each branch surface has zero normal Euler number:
the upstairs totally geodesic sheet has flat normal connection in
constant curvature, and passing to the quotient replaces its normal
plane by the local square map. Pullback to the finite covering of the
sheet shows the downstairs normal Euler number is also zero.

For $b_1$, the cubical cell character splitting gives the real moment-angle
formula of [Suciu–Trevisan](https://arxiv.org/abs/1302.2342): sum the reduced
degree-zero ranks of the induced facet graphs supported on colour evaluations
1, over nonzero characters of the colour space trivial on $H$.
Concretely, the original chamber chain complex splits over rational binary
characters. For a character $c$, its degree-$k$ chains correspond to
the dual simplices of dimension $3-k$ on the facets with $c=0$, with
the cochain differential (up to rescaling). In degree one, Alexander
duality in the dual (S^3) converts reduced degree two on that subcomplex
to reduced degree zero on its complementary induced subcomplex.

## Symplectic reduction

A finite group preserving a symplectic form acts on each fixed
two-dimensional stratum with a symplectic tangent plane. In the
equivariant symplectic normal neighbourhood of a fixed surface one can
smooth the quotient form across the transverse map $z\mapsto z^2$.
In the disc bundle model, with connection form $\alpha$, the fibre
term is $d(r^2\alpha)$ up to normalization. On the quotient replace
its radial primitive by an increasing one proportional to the squared
quotient radius near zero, and match it to the original on the outer
collar. The base term remains symplectic by taking the tube small.
For $H_A$ these disjoint tubes account for all isotropy. Conversely,
if the quotient has a symplectic form making the branch surfaces
symplectic, pull back and add the standard small exact normal
perturbation near the ramification surfaces
([Gompf, Lemma 1](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/1998/0005/0005/MRL-1998-0005-0005-a004.pdf)).
The primitive can be averaged over $H_A$, and its transverse
restriction remains positive. This yields an invariant symplectic form
on the original cover.

For $H_B$, also resolve the isolated $A_1$ points in disjoint
neighbourhoods via the standard symplectic resolution
([Cavalcanti–Fernández–Muñoz](https://arxiv.org/abs/0710.0731)).
Each resolution adds one to $\chi$, leaves $b_1$ unchanged, and
adds one negative class represented by its exceptional sphere.
The quotient signatures before resolution are zero. In the
[Atiyah–Singer (G)-signature formula](https://math.uchicago.edu/~shmuel/tom-readings/AS%20III.pdf#page=38),
an involution's isolated $-I$ points contribute zero and its surface
terms are normal Euler numbers, also zero here. The identity
contributes zero by the signature formula for the hyperbolic metric.
Averaging these signatures computes the signature of the invariant
intersection form, which is the quotient form over the rationals.
Thus $H_A$ gives the stated ($(39,39)$) and the $H_B$ resolution
gives $2\chi+3\sigma=232$.

## Replay and next test

Run `python rank3_quotients.py` beside `check.py`. An independent
integer-pair implementation reproduced the table. The counts are not
a Lean-checked geometry theorem. A preliminary equivariant Todd
integrality test does not rule out either action. Next: compute
rational and integral classes of the marked branch surfaces in the
smaller smooth quotient, then test the simultaneous adjunction
constraints or identify its smooth type by a handle presentation.

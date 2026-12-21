# Rank-two colour actions: 27 candidates remain

On the [Lin–Martelli 128-cell real-hyperbolic manifold](https://arxiv.org/html/2610.15698v1#S2.SS2),
there are 651 rank-two subgroups of the orientation-preserving binary
colour deck group. The earlier local tangent and signed-ridge tests
leave 47. The exact census here excludes 12 of those through their
involutions and another eight by an almost-complex characteristic
number on their resolved quotients. **At most 27** rank-two groups
can preserve a symplectic form. No existence result is implied for any
survivor; this does not address forms without those symmetries.

## Four obstructed involutions

The argument in [the previous quotient-sphere note](QUOTIENT-SPHERES.md)
applies with the following four witnesses. Facets and characters use
the same numbering as the previous replay.

| Involution | Ridge | Character | Cells of sheet (faces, edges, vertices) | Absolute pairing |
|---:|---|---:|---|---:|
| 21 | (40,102) | 47 | (8,20,14) | 8 |
| 42 | (41,103) | 31 | (8,20,14) | 8 |
| 85 | (10,78) | 47 | (8,20,14) | 8 |
| 106 | (11,79) | 31 | (8,20,14) | 8 |

For each quotient, the script checks the absence of isolated isotropy
and obtains Euler characteristic 504. It checks tangent-only isotropy
at the chosen sheet's branched points and the signed side-crossing
orientation. The sheet is a sphere since it is connected and oriented,
with Euler characteristic two. Its normal bundle is flat downstairs:
the original geodesic sheet has a flat normal connection, and isotropy
is trivial on its normal plane. The script prints an explicit directed
cycle in the dual facet graph, supported on facets where the indicated
character is trivial. The signed incidence cochain from that cycle
evaluates with constant sign on all eight pentagons of the sphere, so
the sphere is non-torsion. The signature of each quotient is zero and
its positive rank exceeds one in both orientations. As in the previous
note, adjunction forbids this sphere in a symplectic manifold and a
preserved symplectic form would descend to the smooth branched
quotient. Thus all twelve rank-two groups containing one of the four
involutions are excluded.

## Eight additional exclusions via an integer index

For each of the 35 candidates left by that argument, the computation
checks that all local stabilizers have order at most two. Thus there
are only surface branch points and isolated \(\mathbb R^4/\{\pm1\}\)
points. At stabilizer order two the two possibilities are respectively
two and four normal-coordinate sign flips. Write \(Y=M/H\), and \(a\)
for its number of isolated \(A_1\) points.

If \(H\) preserved a symplectic form, smooth the codimension-two tubes
and take a [symplectic resolution](https://arxiv.org/abs/0710.0731)
at the isolated points, using the symplectic orientation. This gives
a closed smooth symplectic \(Z\) with \(\chi(Z)=\chi(Y)+a\) and
\(\sigma(Z)=\sigma(Y)-a\). The latter correction comes from one
negative exceptional class per point. The quotient signature is zero:
the upstairs hyperbolic signature is zero, and each nonidentity
term in the [equivariant signature formula](https://math.uchicago.edu/~shmuel/tom-readings/AS%20III.pdf#page=38)
vanishes. A two-dimensional fixed set has flat normal bundle,
and at an isolated point with derivative \(-I\) the rotation-angle
contribution is zero. Averaging gives the signature of the rational
intersection form of \(Y\).

An almost-complex closed oriented four-manifold has
\((\chi+\sigma)/4\in\mathbb Z\) by the integer Todd genus (equivalently
the index of its canonical Spin-c Dirac operator). Here
\(\chi(Z)+\sigma(Z)=\chi(Y)\), so the latter must be divisible by four.
The argument works for either orientation of a hypothetical symplectic
form. These exact quotient Euler numbers exclude eight more groups:

| Nonidentity elements | \(\chi(Y)\) | Isolated \(A_1\) points |
|---|---:|---:|
| 26, 47, 53 | 382 | 220 |
| 31, 37, 58 | 382 | 220 |
| 26, 111, 117 | 322 | 100 |
| 37, 95, 122 | 322 | 100 |
| 31, 101, 122 | 362 | 180 |
| 47, 90, 117 | 362 | 180 |
| 53, 90, 111 | 342 | 140 |
| 58, 95, 101 | 342 | 140 |

The replay computes Euler characteristic from the chamber-face orbits
and checks it independently against the alternating fixed-cell form
of Burnside's formula.

## Surviving cases and a checked hypersurface route

Of the 27 survivors, exactly one action is free, with nonidentity
elements (15,48,63). The group's free quotient is itself a genuine
closed hyperbolic four-manifold, of Euler characteristic 272. Exactly
one other survivor has no isolated \(A_1\) points: (63,64,127), with
\(\chi=152\) and fixed surfaces. The remaining 25 have isolated points.

For the route through an embedded separating L-space, as in
[Agol–Lin](https://arxiv.org/abs/1812.06536), the native dodecahedral facet
sheets do not supply such a hypersurface. There are 20 orientable
facet types upstairs, each with rational \(b_1=15\). Across the 27
surviving quotients every orientable native facet-sheet image has
rational \(b_1\ge2\). The replay computes this by character splitting
on the dual icosahedron of each dodecahedron: sum reduced component
counts of induced graphs supported on character value 1, with the
facet's normal colour and the quotient subgroup in the kernel. This is
the [real toric cell formula](https://arxiv.org/abs/1302.2342) applied
to the facet sheet, and excludes these particular hypersurfaces as
rational homology spheres, not arbitrary embedded hypersurfaces.

Run `node rank2-census.mjs`. This is an exact finite replay plus the geometric arguments
above, not a Lean-checked or externally refereed result. The free
quotient and the pure surface-branched quotient are the cleanest
next targets.

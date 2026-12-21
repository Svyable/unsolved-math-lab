# A 16-fold Lin–Martelli cover with no usable rational-homology-sphere cuts

## Result and exact scope

Let X be Lin–Martelli's genuine closed hyperbolic **128-chamber manifold** from [§2.2](https://arxiv.org/html/2610.15698v1#S2.SS2), not their symplectic π-orbifold. There is an explicit regular degree-16 cover X'→X, obtained by adding four binary facet-parity characters, for which **every** embedded connected two-sided rational homology 3-sphere in X' or any finite cover of X' separates, and one side has zero real intersection form. It therefore cannot supply either a nonseparating L-space obstruction or the two-positive-side L-space cut. This applies to arbitrary embeddings, not only totally geodesic walls. It does **not** prove X or X' symplectic or nonsymplectic.

The core bridge is from a finite coloring to a group-theoretic vanishing theorem: when every lifted Coxeter mirror is two-sided, Agol's wall-doubling construction embeds the ambient group into the class of residually finite rationally solvable (RFRS) groups. Every map from a group with H₁(−;ℚ)=0 to such an ambient group is trivial. This is stronger than the previous mod-two rank obstruction [on X](RACG-WALL-MOD2-GATE.md), but requires passing to the specified cover.

## 1. Exact coorientation criterion and refinement

Write W for the right-angled Coxeter reflection group and V=(ℤ/2)^120 for its facet-parity abelianization, with basis e_v. Let λ:V→(ℤ/2)^7 be the published coloring; X is the quotient by the kernel of its pullback to W. Let lk(v) denote the neighbors of v in the facet adjacency graph.

For a subgroup cut out by an augmented elementary-abelian coloring Λ, the lift of the mirror of type v is two-sided exactly when

    Λ(e_v) ∉ span{Λ(e_w):w∈lk(v)}.                            (1)

To see this, the setwise stabilizer of the reflecting hyperplane is the reflection centralizer W_{star(v)}=⟨s_v⟩×W_{lk(v)}. This is the centralizer fact for a generating reflection in a right-angled Coxeter group (also immediate from reduced words). Neighbor reflections preserve the two sides of this hyperplane; the v-reflection swaps them. There is a side-reversing stabilizer element in the kernel if and only if Λ(e_v) is in the displayed span. Distinct mirrors of the same original facet type do not cross: two crossing mirrors are distinct members of the link of a local chamber face, whose generating reflections have distinct independent facet parities. Hence the preimages of each original facet in the torsion-free cover are embedded unions of hypersurfaces. Since X is oriented, two-sidedness also gives orientability.

In the quaternion model of the dual 600-cell [Lin–Martelli §2.1](https://arxiv.org/html/2610.15698v1#S2.SS1), the 24 Hurwitz units consist of the eight axis units and the sixteen units with each real coordinate ±1/2. They form a subgroup; their five left cosets partition the 120 vertex quaternions. Each coset is an independent set in the adjacency graph: quaternion multiplication by a unit is an orthogonal transformation, and dot products within the Hurwitz units cannot equal the golden-ratio adjacency value φ/2. We also directly check all 720 edges and the 120-vertex coset partition in exact ℤ[φ] arithmetic.

Assign one indicator to each coset, keep four indicators, and add them to λ. The omitted indicator equals the sum of the four plus the constant-one character, which is already the orientation character of λ. Thus all five indicators are available as characters of Λ. The indicator for the coset of v detects v and vanishes on every neighbor, proving (1). Row rank is exactly 11, compared with 7 originally, so this is a regular degree-16 refinement (2⁴), not an irregular quotient.

**Lower bound for any facet-parity refinement.** Call a vector dangerous if it has λ-parity zero and is e_v plus a sum of neighbors of some central v. Any successful refinement must be nonzero on every dangerous vector. The following parity supports form the nonzero part of a 2-plane, and the listed centers check that each is dangerous:

| Support | Center |
| --- | --- |
| 0,1,10,11 | 1 |
| 0,10,20,30 | 0 |
| 1,11,20,30 | 1 |

Thus any simultaneous coorientation refinement by facet parities needs at least two new independent characters, i.e. degree at least four. The exact replay also shows that no proper subspace of the four-dimensional additional Hurwitz-coset character space works. We do not claim minimality among arbitrary refinements or arbitrary covers.

## 2. What coorientation proves for every wall

In the proof of [Agol, Criteria for virtual fibering, Theorem 2.2](https://arxiv.org/pdf/0707.4522#page=3), one starts with a finite-index manifold subgroup in which all original reflecting facets lift as embedded, two-sided, orientable hypersurfaces. The theorem gives the full facet-parity kernel as one example, but the proof uses exactly the displayed wall property. In a cofinal chamber-doubling tower, each step on this subgroup is either trivial or index two. Its parity is the mod-two reduction of signed intersection with the corresponding lifted, cooriented walls, hence kills the kernel of rational abelianization. Taking cores as in that proof gives an RFRS chain. Our subgroup meets those hypotheses by (1); each of its subgroups is RFRS by restricting the chain. In particular every connected finite cover of X' has an RFRS fundamental group.

If H has H₁(H;ℚ)=0 and φ:H→Γ with Γ RFRS, induction places φ(H) inside every term Γ_i of the chain: whenever the image lies in Γ_i, its map to the rational abelianization of Γ_i is zero, hence the image lies in Γ_{i+1}. The intersection is trivial. A rational homology 3-sphere Y in a cover of X' thus has trivial ambient fundamental group image, whether or not it is incompressible. The [earlier cutting argument](RACG-WALL-MOD2-GATE.md) now applies without any mod-two rank assumption: a nonseparating Y would give a nontrivial free splitting of the one-ended ambient group, by van Kampen after killing the trivial wall image. In the separating case, one side group has trivial image for the same reason, lifts to the contractible universal cover, and its real intersection form vanishes. Consequently b₂⁺=0 on that side.

A genuine cut candidate downstairs cannot simply be moved to this cover. If an embedded rational homology sphere Y⊂X has nontrivial ambient image, this image is infinite (X has torsion-free fundamental group). Its intersection with π₁(X') is still infinite, so **each** lifted component of Y in X' has nontrivial ambient image and positive first Betti number by the RFRS argument. Each such component is a regular cover of Y with elementary abelian 2-group deck group, of degree dividing 16 and at least two. Thus the lifting loses the L-space property even though the ambient hyperbolic metric lifts. This does not rule out a cut in X or in incomparable covers.

## 3. Fibonacci controls: all three double covers have rational b₁=1

This new obstruction does not exclude M₆ or M₁₂ downstairs by lack of positive-b₁ lifts. In fact, for **every** n divisible by three the three connected double covers of M_n have rational b₁ exactly one. Use the presentation F(2,2n)=⟨x_i | x_i x_{i+1}=x_{i+2}⟩ (cyclic indices), from [the Fibonacci manifold literature](https://arxiv.org/pdf/2009.06691#page=2). The base M_n is a rational homology sphere and an L-space by [Agol–Lin §4](https://arxiv.org/pdf/1812.06536#page=6). (The present claim concerns only the connected double covers, not the branch-cover degree of M_n itself.)

Over ℤ/2, the characters satisfy χ_{i+2}=χ_i+χ_{i+1}. Since 3 divides 2n, the nontrivial characters are the three cyclic rotations of (0,1,1). Over ℚ use the sign local system s_i=(−1)^χ_i. Twisted cocycles have values y_i on the generators and satisfy y_{i+2}=y_i+s_i y_{i+1}; this follows by applying the cocycle rule to the relator. For each nonzero period-three sign pattern the product of its three transfer matrices [[0,1],[1,s_i]] squares to I. Thus over 2n divisible by six the cyclic closing equations are automatic and the twisted cocycle space has dimension two. The twisted coboundaries have dimension one (the character is nontrivial). By splitting the rational two-sheet permutation representation into invariant and sign summands, the double cover has b₁=0+1. In particular every nontrivial regular 2-group cover of these controls has b₁≥1 by transfer from a double quotient.

This is a filter, not an embedding of M₆ or M₁₂ into X. A search for a downstairs obstruction must still exhibit a concrete embedding or immersion and the relevant ambient wall image. Working only in the cooriented tower cannot produce the desired L-space.

## Replay and certification boundary

Run `node research/lin-martelli-ridge/cooriented-rfrs-cover.mjs` for the exact coordinate partition, cover rank, 2-plane obstruction, coset-subspace exhaustion, and three Fibonacci monodromies. The topological arguments are written and use the primary results linked above, not Lean-checked or externally refereed. No claim of a new RFRS theorem or a resolution of LeBrun's question is made.

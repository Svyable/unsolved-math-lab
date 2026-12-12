# Seven-ridge obstruction on the Lin–Martelli cover

**Latest:** [the rank-two census](RANK2-CENSUS.md) reduces the 47 locally viable rank-two groups to 27. Both surviving rank-three actions were already [excluded by a common involution quotient](QUOTIENT-SPHERES.md).

**Internal research note.** On the closed real-hyperbolic manifold
\(\widetilde M\) of [Lin–Martelli, v1, §2.2](https://arxiv.org/html/2610.15698v1#S2.SS2),
no subgroup of rank at least four in the binary colour deck group preserves
an almost-complex structure or a nondegenerate two-form. In particular no
such subgroup preserves a symplectic form. This does **not** obstruct
symplecticity without those symmetries. Nor does it concern the symplectic
orbifold \(M\), which is a different space.

## Proof draft

Use the right-angled 120-cell chamber and write colour translations as
\(V=\mathbf F_2^7\), encoded with \(e_1\) the low bit. The orientation-preserving
translations form \(V^+=\ker\beta\), where \(\beta\) sums the first four
coordinates (each facet colour has \(\beta=1\)). All symmetries of an
almost-complex structure or a nondegenerate 2-form preserve the orientation
it determines; on the connected cover this means they lie in \(V^+\).
It suffices to consider a rank-four subgroup \(H\).

**Signed ridge paths.** Take a chamber ridge with normal facet colours
\(a,b\) and five edge-crossing colours \(c_1,\ldots,c_5\). The element
\(f=a+b\) fixes its lift, acting by minus the identity in both normal
directions and the identity on the tangent plane. The lift lies in a
two-dimensional component of the fixed set of \(f\). Crossing the
\(c_i\)-edge of a polygon copy moves to the copy with label increment
\(c_i\). With orientations measured in the reference polygon coordinates,
continuous orientation transport reverses sign at that step, since the local
gluing develops across the edge by reflection. The two normal labels
\(a,b\) identify polygon copies pointwise and contribute no tangent change.
These descriptions also follow directly from the local right-angled
reflection chart.

Consequently, if \((h,1)\) lies in the binary span of
\((a,0),(b,0),(c_1,1),\ldots,(c_5,1)\), there is a path in the fixed surface
from an interior point to its translate by \(h\) with odd orientation
transport relative to translation. To see this, realize a word in the
generators by successively crossing the chosen edges at their interiors,
joining steps through the polygon interiors; normal steps change only the
label of the same polygon. For \(h=0\) this directly contradicts orientability.
More generally if \(f,h\in H\), this contradicts an \(H\)-invariant
orientation of the fixed surface. An \(H\)-invariant nondegenerate two-form
gives such an orientation: the + and − eigenspaces of \(f\) are orthogonal
for the form, so its restriction to the tangent plane is nondegenerate.
An invariant almost-complex structure preserves the tangent plane and
orients it as a complex line. No closedness or gauge theory is required.

**Seven ridges.** The table indexes a facet \(q_i p^k\) by \(10i+k\), and
an edge of the dual 600-cell identifies the ridge.

| Dual edge | Normal colours | Edge-crossing colours | \(f\) |
|---|---|---|---:|
| 0,1 | 98,81 | 34,66,2,34,2 | 51 |
| 0,19 | 98,17 | 81,34,66,65,1 | 115 |
| 0,29 | 98,65 | 81,17,66,2,1 | 35 |
| 1,21 | 81,65 | 98,34,17,66,1 | 16 |
| 0,39 | 98,1 | 81,65,2,34,17 | 99 |
| 1,31 | 81,1 | 98,66,65,2,17 | 80 |
| 20,30 | 66,2 | 98,81,65,1,4 | 64 |

Set \(W=\langle16,35,64\rangle\subset V^+\). The first six rows all
admit \((0,1)\) in the signed span, and their involutions are exactly
\(W\setminus\{0,64\}\). For the last row the signed span contains
\((3+w,1)\) for every \(w\in W\), with addition given by XOR.
For the first six rows one can use the XOR equalities
`34^66^2=98`, `81^65^1=17`, `81^17^1=65`,
`98^34^17=81`, `81^65^17=1`, and `66^65^2=1`.
Each uses three edge colours and one normal colour, so it returns to the
same lift with reversed tangent orientation.
Here is a short direct check of the last fact: combine the normal colour
2 with edge colour 1, and use
\[
 (3,1)=(2,0)+(1,1),\quad
 (16,0)=(81,1)+(65,1),\quad
 (35,0)=(98,1)+(65,1),\quad
 (64,0)=(66,0)+(2,0).
\]
If \(H\) avoids the first six
involutions, dimension forces \(H\cap W=\langle64\rangle\), so \(H+W=V^+\).
In particular \(H\) contains some \(h\in3+W\), as well as 64. The last
ridge now contradicts an invariant orientation. This proves the claim.

## Verification and scope

- `python check.py` (Python 3.10+) reconstructs the 600-cell using the
  coordinates and dot product in [§2.1](https://arxiv.org/html/2610.15698v1#S2.SS1),
  over \(\mathbf Z[\phi]\) with integer pairs after scaling by 2. It checks the
  incidence and colours, including all seven rows. It also independently
  enumerates every subgroup of \(V^+\) and checks the vertex test and signed
  ridge reachability. At a vertex the tangent representation is four
  coordinate sign characters; a nondegenerate invariant 2-form exists
  exactly when the four characters can be paired equally, which explains
  the three pairing masks. Three explicit vertices suffice for rank five:
  the evaluations of an extra kernel character must have weight two on
  each of `[98,81,34,66]`, `[98,81,34,2]`, and `[98,81,66,2]`.
  That would make its values on 34, 66 and 2 equal; 98 is their XOR.
- `lean RidgeCertificate.lean` on Lean 4.35.0-rc2 kernel-checks the finite
  signed-span assertions. It does not formalize the coordinates, the
  dimension argument, or the hyperbolic and differential-topological bridge.

| Rank | Total | Pass vertex test | Pass vertex and ridge tests |
|---:|---:|---:|---:|
| 1 | 63 | 63 | 31 |
| 2 | 651 | 527 | 47 |
| 3 | 1395 | 435 | 2 |
| 4 | 651 | 10 | 0 |
| 5 | 63 | 0 | 0 |
| 6 | 1 | 0 | 0 |

The two rank-three groups that pass both necessary tests are
\(\langle21,42,64\rangle\) and \(\langle21,42,79\rangle\). Passing is not a
construction. It leaves open even the existence of an invariant
almost-complex structure for either group.

[Lin–Martelli, Remark 0.1 and following paragraph](https://arxiv.org/html/2610.15698v1#S0.R1)
already note specific bad Klein-four isotropy for the composite branched
cover and a gauge-theoretic obstruction for certain spin-c classes.
This note uses a different finite certificate to address **every** rank-four
colour subgroup, not just the composite deck action. The result is for
internal review; no priority, referee approval, or unrestricted
symplecticity claim is made.

## Follow-up

[The two rank-three quotients](RANK3-QUOTIENTS.md) records the exact branch and
singularity counts and the reduction to the smaller smooth quotient.

### Free hyperbolic quotient

[Exact section census and character limitation](FREE-QUOTIENT-SECTIONS.md): all chamber-centered orthogonal sections, together with the native ridges, leave a 256-dimensional split block in rational homology unmeasured. They cannot give a Davis-style bound by themselves.

### Purely branched quotient

[Symplectic 32-chamber π-orbifold](PURE-BRANCH-SYMPLECTIC.md): the free involution on the published 64-chamber intermediate preserves a symplectic form constructed using invariant branch data. Quotient Euler characteristic is 152, and the hyperbolic metric has 100 disjoint singular surfaces. This does not construct a symplectic form on the genuine hyperbolic cover.

[Exact rational branch adjunction](BRANCH-ADJUNCTION-CHARACTERS.md): rank-24 isotropic locus; precisely 16 orientations satisfy the full signed rational adjunction test, even with canonical square fixed. The integral and symplectic-realization questions remain.

[Distinct hyperbolic covers and the basic-class test](COVER-BETTI-SIGN-ORBITS.md): the two branch covers of the same 32-chamber base have different first Betti numbers; the sixteen signed adjunction patterns split into two eight-element oriented orbits. This gives a concrete restriction test for gauge theory.

[All 160 native ridge adjunction tests](ALL-RIDGE-ADJUNCTION.md): the branch signs force saturation on another 40 genus-two sheets, but all 160 inequalities still admit a rational class of square 304.

### LB-008 is not a symplectic base

[LB-008 is the smooth rank-three quotient H_A](LB008-SPHERE-OBSTRUCTION.md): it has an essential embedded square-zero sphere. The exact census finds ten such ridge spheres in a one-dimensional span. This retires the 16-chamber symplectic-base route.

### LB-007: the whole branch span is accounted for by tori

[The new torus and complementary linking certificate](LB007-ALL-BRANCH-TORI.md) extends the parallel four-torus test from 20 components to all 100. Every basic class must evaluate to zero on the full branch span under the written geometric identification. This does not decide symplecticity of the underlying manifold or either hyperbolic cover.

- [Mixed genus-two adjunction](MIXED-GENUS-TWO.md): ten branch classes split as sums of genus-two translates in R_89, forcing adjunction saturation; exact replay and a Lean arithmetic bridge.

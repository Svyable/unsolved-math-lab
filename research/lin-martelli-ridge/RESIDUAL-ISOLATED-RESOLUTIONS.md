# Fixed surfaces and the isolated resolutions of the residual candidates

This is a follow-up to [the sign-symmetry screen](SIGNED-COVER-SYMMETRY.md) for the genuine closed real-hyperbolic covers U=X/<63> and V=X/<127> of [Lin–Martelli's example](https://arxiv.org/html/2610.15698v1#S2.SS2). It does not decide existence of any symplectic structure or rule out any additional involution by itself.

## Exact finite census

Each remaining positive candidate acts freely, has only isolated fixed points, or has ten genus-three components together with isolated points. In every nonfree case all isotropy in the quotient X/<h,a> has order two. The table gives results for the resolution replacing each isolated A1 point by the disk bundle of Euler number −2 in the chosen orientation. The last column is necessary for its canonical class **if the involution preserves a symplectic form upstairs**, not an existence assertion.

| Cover | Representative | Isolated points | Genus-three surfaces | b1 | b+ / b− after resolution | K² if symplectic |
|---|---:|---:|---:|---:|---:|---:|
| U | 15 | 0 | 0 | 5 | 140 / 140 | 544 |
| U | 26, 90 | 80 | 0 | 3 | 158 / 238 | 544 |
| U | 79 | 240 | 0 | 3 | 198 / 438 | 544 |
| U | 86, 89 | 40 | 10 | 13 | 148 / 188 | 504 |
| V | 15 | 160 | 0 | 3 | 178 / 338 | 544 |
| V | 26, 37 | 80 | 0 | 2 | 157 / 237 | 544 |
| V | 48 | 80 | 0 | 3 | 158 / 238 | 544 |

The cover has Euler characteristic 544. The fixed Euler characteristic is A−4s for A isolated points and s genus-three components. The quotient Euler characteristic is (544+A−4s)/2, checked independently by the two chamber-orbit counts. The fixed surfaces have flat normal bundles and the point rotation has zero local signature defect. Thus the rational quotient signature is zero, and each resolved point adds one negative class, one to Euler characteristic, and nothing to b1. The formula K²=2χ+3σ then gives the last column. For the candidate with free action this is just its smooth quotient. For a symplectic invariant form the resolution is symplectic, as in [Chen's symplectic resolution construction](https://arxiv.org/abs/1708.09428), with codimension-two branch tubes smoothed in the usual way. The fixed surfaces are symplectic for the quotient form and disjoint from the exceptional spheres.

The checker repeats the [native square-zero sphere test](QUOTIENT-SPHERES.md) directly on each residual quotient, allowing isolated singularities elsewhere but excluding them on the sphere, and finds no additional witness. This only rejects this detector; it is not a claim about all embedded spheres.

## Two explicit Seiberg–Witten targets on U

For a=86 or 89 the ten genus-three branch classes in the resolution are rationally independent. The two native colour characters supporting the ten classes are respectively (94,109) and (91,103), with five classes per block. For every fixed ridge the side-colour sign uniquely specifies the character, and its 128 chamber labels lie in one orbit before dividing by its geometric stabilizer. The connecting graph on facets where the character is even contains, for each of the five marked edges, a path between its endpoints using none of the five marked edges. Adding that marked edge produces the signed dual cycle detecting exactly that component within its block, using the cellular cocycle construction in [the quotient-sphere note](QUOTIENT-SPHERES.md). On the other block the pairing is zero by character orthogonality. Pulling these cohomology classes back under the resolution map preserves the detecting evaluations. This proves rank ten, rather than just nonzero individual classes.

If a preserves a symplectic form, the canonical class of the resolved quotient must evaluate to ±4 on each of the ten oriented branch classes by adjunction, and zero on every exceptional sphere. The oriented residual colour translations act on the two blocks by all four sign choices (the checker explicitly verifies this). The translations commute with the involution and extend individually over the resolution. In exponential charts, the map on each link is an orientation-preserving orthogonal map of S³/{±1}, hence isotopic to the identity in such charts via a path in SO(4). Use that isotopy in a collar of the disk bundle. No assertion about a simultaneous group lift is needed. Therefore there must be at least four rationally distinct Taubes basic classes on each mixed resolution with these evaluations and square 504. The same sign argument upstairs gives at least four distinct basic classes of U for any successful mixed action. Vanishing of the relevant restriction vectors would rule out that action; no such vanishing is shown here. This is a sharpened finite target, not an unrestricted test of LeBrun's conjecture.

Replay: `node research/lin-martelli-ridge/residual-isolated-resolutions.mjs`. Exact colour and graph arithmetic with a written geometric argument; no Lean or external verification of this result.

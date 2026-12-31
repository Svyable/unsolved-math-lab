# LB-008 is obstructed by an embedded square-zero sphere

The basis-independent identification is
`LB-008 = X/<21,42,64>`, using the bit convention of both exact checkers.
This is the smooth 16-chamber quotient called H_A in the earlier
[quotient-sphere certificate](QUOTIENT-SPHERES.md). The subgroup,
quaternion coordinates and facet colours in the two checkers agree
entry by entry: the high-bit pattern for the six representatives is
`(5,1,4,0,1,0)`, repeated on the two sets of six rings; the parity of
each ring index determines the low bit and optional middle bit.
The independent 16-chamber cell counts and b₁ agree as well.
Thus the proposed [LB-008 symplectic-base route](https://github.com/Svyable/unsolved-math-lab/blob/c510fa05c95599cd76ef160e7e018f705f8ae324/research/4d-topology/LB008-ATTACK.md)
is excluded, **even without requiring the branch surfaces to be symplectic**.

## An actual smooth sphere, not the singular bigon witness

Take the ridge (110,111) of the right-angled chamber. Its image in LB-008 is
an embedded orientable sphere tiled by 4 pentagons, 10 edges and 8 vertices.
At any point on that sphere with nontrivial stabilizer, the local action is
a half turn in the tangent plane and the identity on the normal plane.
In the smooth branch chart (z,w) → (z²,w) the image is the coordinate
disk w=0, so its quotient image is smooth, not a cone on a knot. The
normal flat connection along the totally geodesic sheet descends: the
smoothing charts come from parallel normal coordinates and the stabilizer
acts trivially there. Hence its normal Euler number and self-intersection
are zero. An oriented cycle along the dual decagon 110,…,119 gives a
signed integer ridge cochain in character 51, with zero boundary sum at
every facet. It evaluates to 4 on the sphere. The details and explicit
signs are in the earlier certificate; this proof does not use or contest
the separate characteristic-class or nonslice link calculations.

LB-008 has χ=36, b₁=22 and b₂=78. The signature is zero: the hyperbolic
cover has signature zero and every nontrivial equivariant signature term
is zero, since the only fixed sets are surfaces with zero normal Euler
numbers (or are empty). Thus b⁺=b⁻=39. A non-torsion square-zero embedded
sphere forces vanishing of the Seiberg–Witten invariants in either
orientation by the adjunction obstruction. For example, if needed to
use a positive-genus formulation, add a trivial local handle to the
sphere and tube two parallel copies together; an embedded genus-one
representative of twice the original class can also be obtained by
tubing the two original parallel spheres twice. Adjunction forces every
basic class to pair trivially with the original class. If there were a
symplectic form, the same argument after the usual reflection-free
square-zero sphere vanishing theorem contradicts Taubes's nonvanishing.
See the [square-zero sphere vanishing theorem, section 2](https://www.math.tohoku.ac.jp/tmj/PDFofTMP/tmp24.pdf).
Consequently LB-008 cannot support a symplectic form in either orientation.

## Independent census

The new replay checks all 720 ridge types. It retains only connected
orientable sphere components with no stabilizer in their interiors or
along edges and tangent-only order-two stabilizers allowed at corners.
Exactly ten such spheres occur in LB-008, one per edge of the dual
decagon 110,…,119. They are all of the type above; on the rational
character decomposition every pairing lies in the character-51 block.
The marked edges form a single cycle, giving rank one for their
rational span: a flow on the induced facet graph can prescribe marked
values exactly when the sum of signed inflow in each component after
removing the marked edges is zero. Equivalently the image dimension is
the number of marked edges minus the increase in component count.
Each sphere therefore gives the same nonzero rational class up to sign.
The same restricted census in the other rank-three action produces no
such sphere directly in its singular quotient; the prior intermediate
quotient obstruction still applies to that action.

Replay: `node research/lin-martelli-ridge/quotient_spheres.mjs` and
`node research/lin-martelli-ridge/lb008-sphere-census.mjs`. This does not
decide symplecticity of the two genuine hyperbolic covers of LB-007, or
noninvariant symplecticity upstairs. It retires LB-008 as a symplectic
base, not the original LeBrun question.

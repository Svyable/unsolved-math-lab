# LB-007: characteristic annihilator and relative almost-complex reduction

Status: author-side proof of a general lattice proposition; conditional application to the transcribed quotient model. Not independently reviewed. No symplectic structure or counterexample claimed.

## Proposition (characteristic annihilator)

Let B be a closed oriented smooth four-manifold, and let A_i be pairwise disjoint oriented embedded surfaces of square zero. There is an integral lift K0 of w2(B) with K0.A_i=0 for every i.

Proof. Let Lambda=H^2(B;Z)/torsion, with its unimodular pairing. Let P be the primitive saturation of the span of PD(A_i). P is isotropic, since the pairings of the generators vanish and rational extension preserves isotropy. An integral lift k of w2 exists for an oriented smooth four-manifold. Wu's formula gives k.x = x^2 mod 2 for each x in Lambda. Consequently k.x is even on P. The homomorphism x -> k.x/2 on P extends to Lambda because P is primitive in a finite-rank free abelian group and therefore is a direct summand. Unimodularity represents that extension by pairing with a class u. Choose an integral representative of u. Then K0=k-2u still lifts w2, and annihilates P. This argument does not require the original span to be primitive or B to be spin. QED.

## Application to LB-007 (conditional on geometric identification)

The previous certificate supplies L with L.A_i=+/- (g_i-1). Reorient each A_i so this value is positive. Put K=K0+2L. Then K lifts w2 and K.A_i=2g_i-2. The square-zero hypotheses follow for a smooth simple double branched cover with disjoint totally geodesic ramification surfaces: the normal connection of such a surface in constant sectional curvature is flat, hence its oriented Euler number is zero; the downstairs normal bundle is the square of the upstairs oriented normal line bundle. In the colour model, every nontrivial stabilizer for the common base is the same half-turn in exactly two normal directions; this is a finite-model check, not independent verification of the primary paper.

Choose a genus-two branch A and write a=PD(A). Then (K+2na)^2=K^2+8n, and every branch evaluation is unchanged. The characteristic square congruence K^2=signature(B) mod 8 implies that the target 304 is reachable when signature(B)=0. The latter follows from the simple double-cover signature formula if the geometric model and square-zero normal bundles are established. Thus a characteristic class of square 304 and all saturated adjunction evaluations exists without computing w2, assuming those hypotheses and the integral certificate.

## Relative almost-complex consequence

For a closed oriented smooth four-manifold, the prescribed-Chern-class almost-complex criterion applies when c reduces to w2 and c^2=2chi+3signature. See https://web.math.princeton.edu/~szabo/HeegaardBook.pdf (section 4.4; theorem is standard). Apply it to c=-K above. Moreover, the resulting J can be adjusted along the disjoint A_i to preserve their tangent planes with their chosen orientations: on each surface the prescribed split complex structure on TA_i plus its oriented normal bundle has c1 evaluation chi(A_i)+A_i^2=2-2g_i, equal to c.A_i. For a fixed metric adapted to the tangent-normal splitting, positive orthogonal complex structures form an S^2-bundle; two sections over a surface are homotopic if their c1 agrees, because their difference obstruction is in H^2(A_i;Z) and c1 changes by twice that obstruction (the twistor fibre has Chern number +/-2). Extend those homotopies to disjoint tubular neighbourhoods. Hence an almost-complex structure with every A_i J-holomorphic is available. This does not make it integrable or symplectic.

## Closed two-form and the remaining global condition

The class K has positive square and positive evaluations on every oriented branch. Choose a closed real two-form representing K. On a tubular neighbourhood of each A_i it is cohomologous to a product symplectic form with matching total area (the oriented normal bundle is trivial since its Euler number is zero). The difference is exact on the neighbourhood. A cutoff of a primitive patches the local form into the global closed representative, making it symplectic near each branch without changing its class. The global integral of its square is 304. These properties do not ensure pointwise nondegeneracy elsewhere.

A globally symplectic form on B making every A_i symplectic would lift, after the standard local correction of the pullback at simple ramification, to both of the hyperbolic double covers (see Gompf, https://intlpress.com/site/pub/files/_fulltext/journals/mrl/1998/0005/0005/MRL-1998-0005-0005-a004.pdf). This global symplectic step is unproved. Almost-complex existence, positive square, and local symplectic models do not establish it.

## Replay / formalization

On 2026-12-07 the existing bundle's integral_base.py and rank_complete.py were replayed successfully. The former reported 32 vertices, 1920 edges, 6240 two-cells, 960 branch bigons, F2 ranks 1832/1852, and an exact 160-cell witness with a rejected mutant. The latter reproduced all corrected rational ranks and stabilizer/genus counts. The primary full text remains inaccessible in this session; geometric identification stays conditional.

The Lean file Topology4DCharacteristic.lean expresses the split-lattice cancellation with an explicit retraction and a representability assumption, together with the numerical square adjustment. It is not compiled or kernel-checked in the current environment. It does not formalize topology, the primitive-saturation splitting theorem, Wu's formula, or the symplectic existence step.

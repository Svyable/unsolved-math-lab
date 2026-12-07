# LB-007: spin complement and relative almost-complex construction

Status: author-side proof candidate, not independently reviewed or Lean checked. No symplectic counterexample is claimed.

## Geometric model

Take the compact regular right-angled hyperbolic 120-cell P, with dual regular 600-cell. The exact coordinate set in lb_exact.py equals the standard scaled 600-cell vertex set (checked in lb007_spin_complement.py). Use the specified binary facet colors and glue 128 copies by color translations/reflections. Independence at every vertex gives a smooth closed hyperbolic X; the orientation character is parity on bits 0–3. For H={0,63,64,127}, every vertex stabilizer in H is trivial or <64>, and in the latter case 64 is exactly a sum of two incident facet colors. Thus the quotient B=X/H is smoothable by the normal disk chart z -> z². It has disjoint branch surfaces A, 80 genus 2 and 20 genus 3; normal orientability is checked by the normal character on the gluing span, with 63 pairing distinct components. The totally geodesic ramification surfaces upstairs have flat oriented normal connection, hence zero Euler number; the downstairs normal Euler number is twice this, also zero. In particular every A_i.A_j=0. The finite model is defined independently of the inaccessible full Lin–Martelli manuscript; no claim of exact identification with its named example is needed.

Dual cell counts in B are 32,1920,6240,6000,1800, giving chi=152. The free quotients X/<63>, X/<127> are closed oriented hyperbolic four-manifolds, each a double branched cover of B. The double-cover signature formula and zero branch squares give sigma(B)=0.

## Spin complement lemma

Let U=B minus the union A. The complement retracts onto the part of the barycentric dual decomposition attached to primal faces not contained in A. Its two-skeleton uses every dual edge and only ordinary square relators (5280); the 960 branch bigons are absent. Across a facet, hyperbolic holonomy is the reflection in its spacelike unit normal. In Pin(4,1), using Clifford convention v²=+1 for spacelike v, lift each reflection by its normal, multiplied by (-1)^s for the sign assigned to its dual edge. Inverse edge lifts coincide. On each ordinary square the two normals are orthogonal, so the unsigned product of alternating four lifts is -1. The sign masks give sum s=1 mod 2 on all these squares. Consequently the lifted edge transports satisfy every 2-cell relation; on loops their product is a lift of the orientation-preserving hyperbolic holonomy into Spin(4,1). The flat Lorentz bundle is TU plus the trivial timelike line, via the developing map. Reduction along the timelike unit section gives a spin structure on U. This argument requires the standard dual CW and reflection holonomy identifications; reviewers should specifically audit them.

The certificate has 16 masks, 840 signed edges of 1920, and rejects a one-bit mutation in 50 squares. It was replayed locally using the exact coordinate model, as was the previous 160-cell integral cycle.

## Characteristic class lemma

Since w2(B)|U=0, exactness and excision/Thom isomorphism for the oriented codimension-two A give w2(B)=sum epsilon_i PD(A_i) mod 2. Thus K0=sum epsilon_i PD(A_i) is an integral lift of w2 with K0.A_i=0. No assertion that B is spin and no explicit choice of epsilon_i is needed for existence.

The verified integer cycle supplies L with |L.A_i|=g_i-1. Set K'=K0+2L; it is characteristic with saturated evaluations. Orient each A_i so K'.A_i=2g_i-2. For genus-2 A_j, set K=K'+2n PD(A_j). It remains characteristic with the same evaluations and K²=K'²+8n. By the characteristic square congruence K'²=sigma(B)=0 mod 8, choose n=(304-K'²)/8. Then K²=304=2chi+3sigma.

## Relative almost-complex lemma

Choose a spin-c structure with determinant c1=-K. On disjoint tubular neighborhoods of A_i choose a product complex structure on oriented TA_i and trivial normal plane. Its determinant restricts to chi(A_i)=-K.A_i, so the restricted spin-c structures are isomorphic (H²(A_i;Z) has no 2-torsion). The prescribed product structure supplies a nowhere-zero positive spinor there. The sole obstruction to extending a unit positive spinor across the four-dimensional B lies in H⁴(B,A;Z), isomorphic to H⁴(B;Z). It maps to c2(W+), whose evaluation is (K²-2chi-3sigma)/4=0. Hence the spinor extends, defining a global almost-complex J agreeing with the product structures near A, with canonical class K.

The class [K] has positive square and positive branch areas. Choose local product symplectic forms with those areas, and a global closed representative of [K]. The difference on each tube is exact, so cutoff corrections make the representative equal to the local forms on smaller tubes. It is not known to be nondegenerate on the complement. A compatible metric gives a global nondegenerate 2-form agreeing with the local forms, but this form need not be closed. This is formal relative symplectic data, not a symplectic structure.

## Remaining decisive gap

Produce a global closed nondegenerate 2-form on B restricting positively to the A_i (not necessarily in the selected canonical class). A relative closed symplectic existence theorem cannot be assumed from an open-manifold h-principle. If the form exists, the standard symplectic branched-cover construction gives forms on both hyperbolic double covers. Alternatively, a rigorous obstruction to this realization would close this route. Nonzero SW invariants address the related vanishing question; a formal almost-complex structure does not imply SW nonvanishing. No claim of novelty or independent proof acceptance.

References: https://arxiv.org/abs/2610.15698 (context, full text unavailable); https://arxiv.org/abs/math/0304113 (branched-cover symplectic construction); https://arxiv.org/abs/1512.03661 (hyperbolic 4-manifolds).

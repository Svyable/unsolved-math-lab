# A single holonomy word rules out Fibonacci hypersurfaces in the 120-cell tower

## Claim and scope

Let W be the reflection group of the compact right-angled regular hyperbolic 120-cell. Let X be any closed orientable hyperbolic four-manifold with lattice contained in W, including the genuine 128-chamber manifold of [Lin–Martelli §2.2](https://arxiv.org/html/2610.15698v1#S2.SS2) and its finite covers. Let M_n be the n-fold cyclic branched cover of the figure-eight knot with its hyperbolic metric, n≥4.

**No finite cover of M_n admits any totally geodesic immersion in X when 5 does not divide n.** In particular this excludes M₆ and M₁₂, the two arithmetic Fibonacci L-space candidates that survived both the mod-two group test and the positive-Betti cover test. In fact arithmeticity rules out the other n except n=5; the geometric conclusion for finite covers of M₅ is not claimed. The original M₅ is ruled out in this reflection tower by the [separate mod-two gate](RACG-WALL-MOD2-GATE.md), not by the trace obstruction.

This does not exclude arbitrary smooth embeddings of M₆ or M₁₂, or show that X is symplectic or nonsymplectic. It closes the named geodesic search, rather than bounding a finite sample of possible planes.

## 1. Ambient rational traces are absolutely bounded

Set k=ℚ(√5), φ=(1+√5)/2. In the centered hyperboloid model take B=diag(−φ/2,1,1,1,1). A facet normal is (1,v), with v one of the 120 unit quaternions in [Lin–Martelli §2.1](https://arxiv.org/html/2610.15698v1#S2.SS1). To see the scale, the unit directions of the facet normals of a centered regular 120-cell are the vertices of its dual regular 600-cell. Adjacent directions have dot product φ/2, so the equal time components are fixed by the requirement that adjacent hyperplanes intersect orthogonally. Equivalently, scale the time coordinate in the usual Lorentzian model to obtain exactly the normals and form above.

Reflection in n=(1,v) is x ↦ x−2B(x,n)n/B(n,n). Its denominator B(n,n)=1−φ/2 is positive. All reflections are over k and preserve B. At the nonidentity embedding σ:k→ℝ, φ maps to (1−√5)/2<0; the form σ(B) is positive definite. Hence σ(g) is conjugate to a real orthogonal matrix for every g∈W. In particular

    tr(g) ∈ ℚ  ⇒  |tr(g)| = |tr(σ(g))| ≤ 5.                 (1)

For any oriented totally geodesic immersion of a hyperbolic 3-manifold into the oriented X, the image group in SO⁺(4,1) preserves the lifted geodesic hyperplane and acts trivially on its normal line: its action on the hyperplane preserves intrinsic orientation and the ambient action preserves orientation. Its trace is therefore 1 plus the standard Lorentz trace on the hyperplane. This applies to immersions with self-intersection, since it is a statement about equivariant lifts.

## 2. The meridian-difference word has traces in the wrong real field

Use the complete hyperbolic figure-eight cone orbifold with cone angle 2π/n, constructed by [Hilden–Lozano–Montesinos-Amilibia](https://www.ms.u-tokyo.ac.jp/journal/pdf/jms020301.pdf). Its n-sheeted cyclic meridian kernel is the smooth branched cover M_n. Pull the geometric PSL₂(ℂ) holonomy back to the knot exterior group; there is an SL₂ lift because H² of the exterior with ℤ/2 coefficients vanishes. This does not require a lift of the orbifold group itself. The holonomy is nonabelian because the hyperbolic orbifold group is a lattice.

For Wirtinger meridians x,y, in [Dubois–Huynh–Yamaguchi, §§3.2 and 5.2](https://arxiv.org/pdf/0706.2213) normal form the SL₂ matrices are

    X=[[sqrt(s),1/sqrt(s)],[0,1/sqrt(s)]],
    Y=[[sqrt(s),0],[-sqrt(s)u,1/sqrt(s)]],
    u²+(3−s−s⁻¹)(u+1)=0.

Here s=e^(±2πi/n) for the geometric meridian, with no change to s from the common choice of lift sign. The word w=xy⁻¹ belongs to the cyclic meridian kernel. Its trace z=2+u by direct multiplication. Put T=s+s⁻¹, m=1+T. The polynomial becomes

    z²−mz+m=0,     1≤m<3.

The discriminant m(m−4)<0, so the two roots are complex conjugates. For P_0=2, P_1=z and P_{j+1}=zP_j−P_{j−1}, Cayley–Hamilton gives tr_SL₂(w^j)=P_j(z). The Lorentz action on Hermitian 2×2 matrices X↦A X A* has real trace |tr A|² (complexify and take the trace of a tensor product). Thus the hypothetical ambient trace of w^j is

    t_j = 1+P_j(z) P_j(conjugate(z)) ∈ ℚ(m).                (2)

It is symmetric in the quadratic roots, or reduce P_j(z)=a_j+b_j z to see t_j=1+a_j²+m a_j b_j+m b_j². This uses the geometric representation of w, not only its abstract group conjugacy class. Since z is nonreal, the reciprocal eigenvalues of w have distinct moduli and one has modulus >1; if both had modulus one their sum would be real. Therefore |P_j(z)|→∞ by the reverse triangle inequality, and t_j→∞ along every infinite subsequence of positive powers.

If 5∤n, ℚ(e^(2πi/n))∩ℚ(e^(2πi/5))=ℚ: the degree of the compositum is φ_Euler(5n)=φ_Euler(5)φ_Euler(n) by coprimality. In particular ℚ(m)∩k=ℚ. If a finite cover of M_n immersed, some positive power w^j would lie in its subgroup and so would all multiples of that power. Every associated t_j would be rational by (2) and the ambient realization over k; it would also be at most 5 by (1). This contradicts divergence. This power argument is why the assertion applies to **all** finite covers, not just the base wall. Exact sample t_2 values at n=4,6,8,12 are 8, 9, 6+2√2, 5+2√3 respectively.

## 3. Arithmeticity handles all remaining n except 5

For completeness, W is contained in the integral orthogonal group of B over ℤ[φ]. Indeed each spatial entry of 2n is in ℤ[φ], the time entry is 2, and in the reflection formula 2/(1−φ/2)=4φ². Entrywise, the correction to the identity is φ² times the product of the column (2,2v) and row (−φ,2v), which is integral. The group is discrete by the admissible-form arithmetic lattice construction (or directly by bounding its compact conjugate and using discreteness of pairs of algebraic integers). Both the form and its restriction to any K-defined Lorentz hyperplane are admissible at the two real places.

For an immersed closed oriented geodesic hypersurface its group fixes exactly the normal line in the standard linear action. There is no common nonzero fixed vector in the hyperplane: a timelike, spacelike or lightlike fixed vector would force the cocompact hyperbolic 3-lattice to have a proper limit set (respectively fix a point, stabilize a proper geodesic plane, or be elementary). Thus the normal line, a common matrix kernel over k, is defined over k. Its B-orthogonal complement is also defined over k. The hypersurface group preserves the full lattice given by intersecting this complement with ℤ[φ]^5; hence it is a subgroup of the arithmetic discrete orthogonal group of the restricted form. It has finite index by finite hyperbolic covolume (infinitely many fundamental regions of a discrete overgroup, each with positive volume, would have infinite total volume). Thus the hypersurface group is arithmetic. The [figure-eight cone-orbifold classification](https://www.ms.u-tokyo.ac.jp/journal/pdf/jms020301.pdf) lists exactly n=4,5,6,8,12 among finite hyperbolic branches with arithmetic lattice. Arithmeticity is commensurability-invariant; both M_n and any finite cover have the same arithmeticity as their cone orbifold. Section 2 eliminates four of those five, leaving only n=5 as a possible commensurability class. Agol–Lin embed the original M₅ in a different arithmetic ambient construction; our mod-two obstruction to embedding that original manifold in a right-angled Coxeter subgroup does not contradict their theorem.

## Replay and next target

Run node research/lin-martelli-ridge/fibonacci-holonomy-gate.mjs for all 120 integral reflection matrices, 720 adjacent orthogonal pairs and 476 powers in the four arithmetic control cases. It checks exact finite algebra, not the geometric arguments. Written proof, no Lean verification or priority claim. The promising surviving routes are an unrelated L-space matching the ambient rational quadratic form, or a genuinely non-geodesic embedding with a nontrivial ambient image. Merely moving the M₆/M₁₂ search to larger covers cannot repair the geometric mismatch.

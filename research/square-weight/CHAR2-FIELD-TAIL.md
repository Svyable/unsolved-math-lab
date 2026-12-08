# Two more uniform PSL tail estimates

Status: proof draft / needs-check; independent mathematical review and novelty review pending. AI-assisted research for Sven Hardy Benson. The original discrete square-weight conjecture remains open. This note studies the probabilistic invariant, not the discrete theorem.

Let P be a free product of three fixed odd-prime cyclic factors, with factorwise inversion psi. Use the simple-kernel orbit product in ALTERNATING-TAIL.md. A fixed kernel onto S induces an involution t in Aut(S); its single-chord survival probability is the fraction of S-conjugates of t that commute with t. For each generator image a, the element at is conjugate to t under S, because a has odd order and t inverts it. In particular three generator images yield four involutions generating a group containing S.

## 1. Characteristic two: PGL-implemented fixed PSL kernels

Write S=PSL_d(q), q even, d>=3, and normalize a projective involution to T=I+N, N^2=0 of rank r. Put s=d-2r. All four involutions can be lifted to unipotent matrices of this type. Their common fixed vectors would be fixed by products and hence define an invariant line for S. Thus 4r>=d, so 0<=s<=2r. A rank-r square-zero conjugacy class in GL_d has size Theta(q^D), D=2r(d-r), with absolute constants from the standard centralizer order formula. The number of fixed kernels of this type is O(q^(4D-d^2+1)): at most O(q^(3D)) choices for the three conjugate involutions, divided by the freely acting projective centralizer of t of order Theta(q^(d^2-D-1)). The PGL class and S-class sizes differ by at most d.

Any projective involution commuting with t lifts to I+M where M^2=0 and MN=NM: the unique unipotent lift is preserved by conjugation. In a basis U,W,V of dimensions r,s,r with N mapping V isomorphically to U, its nilpotent part has block form

    M = [[A,B,C],[0,F,E],[0,0,A]].

Write a=rank A and b=rank F. Squaring gives A^2=F^2=0, AB=BF, FE=EA, AC+CA=BE. The number of choices for A,F is O(q^(2a(r-a)+2b(s-b))), with uniform constants. Regard the two vector spaces as modules for F_q[x]/(x^2); the dimension of either intertwiner space for B,E is rs-as-br+2ab, from the length-one and length-two Jordan blocks and dim Hom(J_i,J_j)=min(i,j). The final equation is affine linear in C; if soluble its fiber is a coset of the centralizer of A, of dimension r^2-2a(r-a). Hence for each a,b the number of M is O(q^(D-L)), even without enforcing rank M=r, where

    L = r^2+2b(r-s+b)+2a(s-2b).

The exact identity

    2L = 2r^2-(s-r)^2+(2b+r-s)^2+4a(s-2b)

implies 2L>=r^2, since 0<=s<=2r, 2b<=s. Thus L>=1 and 32L>=d^2. A second identity gives

    16L-(4D-d^2)
      = (2r-s)(2r+7s)+8(2b+r-s)^2+32a(s-2b) >= 0.

Sum over O(d^2) choices of a,b and divide by the S-class size, at least the GL class size divided by d. Writing L_min for the least loss, p_O=O(d^3 q^(-L_min)). After 19 chords the combined exponent is

    4D-d^2+1-19L_min <= 1-3L_min
      <= min(-2,1-3d^2/32).

The polynomial factors in d (including the O(d) choices of r) are dominated by the quadratic exponent decay. The sum over d>=3 and all even prime powers q is finite, by comparison with the sum over integer q>=2. This is a sufficient bound, not an optimal threshold. In particular the coarse exponent ratio 16 is actually attained in the relaxed count, e.g. d=8,r=2,a=0,b=1, so a five-chord bound would need extra information such as rank M=r or prescribed odd orders of the generators.

## 2. Higher-rank pure field automorphisms

Let q=u^2, d>=3, t induced by a field automorphism of order two, possibly composed with a projective linear automorphism. Projective Hilbert 90 reduces it to sigma:x->x^u: lift the cocycle to GL, rescale the lift by a scalar of suitable norm, then apply matrix Hilbert 90. The centralizer of sigma in PGL_d(q) is PGL_d(u), of order Theta(u^(d^2-1)); this follows also by scalar Hilbert 90 applied to projective fixed points. Its conjugacy class in PGL_d(q) has comparable size Theta(u^(d^2-1)), with uniform constants.

Counting triples of conjugates and dividing by the freely acting projective centralizer gives O(u^(2(d^2-1))) fixed kernels. If beta commutes with sigma and is a conjugate by S, beta*sigma is a projective matrix fixed by sigma and of order dividing two. This injection bounds the numerator by the number of involutions (including identity) in PGL_d(u), O(d*u^(d^2/2)), by the same uniform Jordan/semisimple class counts used in LINEAR-TAIL.md. The denominator is at least the PGL class divided by d. Consequently p_O=O(d^2*u^(1-d^2/2)). After five chords the expected survivors per d,u are O(d^10*u^(3-d^2/2)), summable over d>=3 and prime powers u.

## 3. Graph-field automorphisms

Let q=u^2 and d>=3. Let star denote conjugate transpose for the quadratic extension. A projective graph-field involution has the form int(A) tau sigma, where tau sigma sends a matrix to the inverse of its star. Its square being trivial means A=lambda A^star with lambda*lambda^sigma=1. Scalar Hilbert 90 makes A Hermitian by rescaling, and equivalence of nondegenerate Hermitian forms conjugates the automorphism to tau sigma. The centralizer in PGL_d(q) is PGU_d(u): the projective fixed condition is the Hermitian similitude condition, and norm surjectivity permits rescaling to an isometry. Its order is Theta(u^(d^2-1)) with absolute constants.

For any finite group H, Frobenius-Schur indicators and Cauchy-Schwarz give

    #{x in H:x^2=1} <= sqrt(k(H)*|H|),

where k(H) is the number of conjugacy classes. Indeed the count is sum_chi nu(chi)*chi(1), |nu|<=1, and sum chi(1)^2=|H|. For H=PGU_d(u), k(H)<=k(GU_d(u))=O(u^d) uniformly by Fulman-Guralnick's classical group class-number bounds (https://arxiv.org/abs/0902.2238). Thus the involution count is O(u^((d^2+d-1)/2)).

As in the pure-field case, the PGL orbit of t has size Theta(u^(d^2-1)), and the S orbit is at least this divided by d. The number of fixed kernels is O(u^(2(d^2-1))), counting generating triples modulo the centralizer. A commuting conjugate beta maps injectively to an element beta*t of order dividing two in PGU_d(u). Therefore p_O=O(d*u^(-(d^2-d-1)/2)). Seven chords yield exponent

    2(d^2-1)-7(d^2-d-1)/2 = (-3d^2+7d+3)/2.

It is at most -3/2 for d>=3, and decreases quadratically. Hence this family is summable as well. The same argument, with any available uniform centralizer class-number bound, is useful beyond type A.

## 4. Pure graph automorphisms: closing the PSL family

For d>=3 a pure graph involution is int(A) tau, where tau is inverse transpose and A^T=+/-A (in characteristic two the sign is +). Its projective linear centralizer C is the projective similitude group of this nondegenerate bilinear form. We claim the uniform estimates

    |C| = O(q^(d(d+1)/2)),
    #{x in C:x^2=1} = O(q^(d^2/4+d/2)).

For alternating forms, or symmetric forms in odd characteristic, C contains the projective isometry group with index at most two (the multiplier modulo squares); use standard order formulas, Fulman-Guralnick's uniform class-number bounds k(O_d(q)), k(Sp_d(q))=O(q^(d/2)), and the Frobenius-Schur inequality in section 3. Class numbers do not increase under a quotient and satisfy k(H)<= [H:N] k(N) for N normal: Burnside's lemma for N-conjugacy on each coset gives at most k(N) orbits, since each coset intersection with a centralizer is empty or has size |C_N(n)|. These yield the two estimates.

For a nonalternating symmetric form B in characteristic two, define the nonzero linear functional l(v)=sqrt(B(v,v)), represented by a unique vector v0 via B(v,v0)=l(v). Isometries fix v0. If l(v0) is nonzero, its orthogonal complement is alternating and nondegenerate, so the isometry group is Sp_(d-1)(q). If l(v0)=0, the quotient ker(l)/<v0> is nondegenerate alternating of dimension d-2. The kernel of the action on that quotient has at most q^(d-1) elements: fix v0, choose a complement W to it in ker(l), and choose u with B(u,v0)=1. Each w in W maps to w+c(w)v0 for a linear functional c; u maps to u+z+t v0, with z in W determined uniquely by preserving the pairings with W, leaving at most q choices for t. This gives q^(d-2)*q. Thus the full group has order at most q^(d-1)|Sp_(d-2)(q)|, and its involutions number at most q^(d-1) times the number in Sp_(d-2)(q), since each fiber has size at most the kernel. Frobenius-Schur and the symplectic class-number bound give the required estimates. In even characteristic all scalars have square roots, so projective similitudes are represented uniquely by isometries.

As before, beta->beta*t injects commuting S-conjugates into the elements of order dividing two in C. The S orbit size is at least the PGL orbit size divided by d, hence the single-chord probability is O(d*q^(-L)), L=d^2/4-d-1. For d>=6,

    36*(L-d^2/18)=(d-6)(7*d+6)>=0.

All simple quotient kernels together number at most |S|^2<=q^(2(d^2-1)), by counting generating triples modulo inner conjugation. Thus for 50 chords, the contribution at d>=6 is O(d^50*q^(-2-7*d^2/9)), summable.

For d=3,4,5 use a uniform polynomial bound instead. The product of t and its conjugate by g in GL_d(q) is represented, up to inversion/conjugation, by g A g^T A^(-1). Its projective square being trivial says the square of this matrix is scalar. These are polynomial equations in the entries of g of degree at most four. At least one is nonzero over the algebraic closure: for symmetric nonalternating A, scale one nonisotropic line in an orthogonal splitting by a scalar lambda with lambda^4!=1; for alternating A (d>=4), scale one vector of a symplectic pair by lambda with lambda^2!=1, leaving another symplectic pair unchanged. In a suitable basis the product matrix then has two eigenvalues with different squares. Nonzero over the algebraic closure means the polynomial over F_q is nonzero. Schwartz-Zippel gives at most 4*q^(d^2-1) candidate matrices out of q^(d^2), and GL has uniformly positive density among matrices. Passing from PGL to S costs at most d. Thus p_O=O(d/q) for these ranks. With 50 chords the contribution is O(q^(2(d^2-1)-50))=O(q^-2) or smaller.

Together with sections 1--3 and the previous PSL2/odd-characteristic/paired-kernel drafts this covers every automorphism type of PSL_d(q) (standard diagonal, field, graph automorphism classification). This is a coarse sufficient bound, not claimed sharp. The untwisted type-A simple family, including all ranks and fields, is therefore summable for 50 chords.

## 5. Scope

Combined with earlier drafts, for three distinct odd primes, 50 chords give a positive probability of killing the abelianization, every alternating simple quotient, and every PSL simple quotient. Other classical families (including PSU) and exceptional families remain outside this claim. In particular this does not show that probabilistic square weight is finite. The discrete conjecture is unchanged; the pair-plus-triple reduction remains useful, but the full-support/full-support case is open.

## Evidence and prior art

CharTwoTailArithmetic.lean formalizes the linear consequences of the two displayed identities, not the identities themselves or matrix counting. The local verify_char2_tail.py test exhaustively checks 155361 exponent tuples (d=3..100) and enumerates all square-zero matrices over F2 through dimension four. CI replay is separate from the proof draft.

Relevant standard methods: Guralnick and Saxl, Generation of finite almost simple groups by conjugates, https://doi.org/10.1016/S0021-8693(03)00182-0 ; Britnell and Wildon, On types and classes of commuting matrices over finite fields, https://doi.org/10.1112/JLMS/JDQ088 ; Fulman, Guralnick and Stanton, https://arxiv.org/abs/1602.03611 ; Guralnick and Robinson, https://arxiv.org/abs/2407.16926 . These sources are prior art for the methods, not asserted sources of the specific 19-chord bound. No novelty claim is made.

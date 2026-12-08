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

## 3. Scope

Combined with earlier drafts, for three distinct odd primes, 19 chords give a positive probability of killing the abelianization and every alternating simple quotient, every paired PSL kernel, and every PSL fixed kernel with inversion implemented by PGL or a pure field automorphism. PSL_2 was covered previously. Higher-rank graph and graph-field automorphisms, other classical families and exceptional families remain outside this claim. In particular this does not show that probabilistic square weight is finite. The discrete conjecture is unchanged; the pair-plus-triple reduction remains useful, but the full-support/full-support case is open.

## Evidence and prior art

CharTwoTailArithmetic.lean formalizes the linear consequences of the two displayed identities, not the identities themselves or matrix counting. The local verify_char2_tail.py test exhaustively checks 155361 exponent tuples (d=3..100) and enumerates all square-zero matrices over F2 through dimension four. CI replay is separate from the proof draft.

Relevant standard methods: Guralnick and Saxl, Generation of finite almost simple groups by conjugates, https://doi.org/10.1016/S0021-8693(03)00182-0 ; Britnell and Wildon, On types and classes of commuting matrices over finite fields, https://doi.org/10.1112/JLMS/JDQ088 ; Fulman, Guralnick and Stanton, https://arxiv.org/abs/1602.03611 ; Guralnick and Robinson, https://arxiv.org/abs/2407.16926 . These sources are prior art for the methods, not asserted sources of the specific 19-chord bound. No novelty claim is made.

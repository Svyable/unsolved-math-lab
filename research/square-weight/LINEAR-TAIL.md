# Linear simple-quotient convergence for three cyclic factors

Status: proof draft / needs-check. Independent review and novelty audit pending. AI-assisted research for Sven Hardy Benson. No resolution of the discrete conjecture or the full probabilistic threshold is claimed.

Let P be a free product of three fixed odd-prime cyclic groups, with factorwise inversion psi. Use the orbit product in ALTERNATING-TAIL.md: paired simple kernels have single-chord survival probability p_O equal to the proportion of elements of S of order dividing two; a fixed kernel has p_O=|alpha^S intersect C_Aut(S)(alpha)|/|alpha^S|, with alpha the induced involution. It suffices to show sum p_O^5 is finite over the specified family.

## PSL_2(Q) for all prime powers Q

An element of order dividing a prescribed odd prime has a unique odd-order lift in SL_2, with trace in a set of bounded size. Each trace fiber has O(Q^2) lifts by the determinant equation. Dividing generating triples by inner conjugation gives O(Q^3) kernels. The involution proportion is O(1/Q), so paired kernels contribute O(Q^-2).

Fixed kernels implemented by a PGL involution have p_O=O(1/Q): the centralizer has order Theta(Q), class size Theta(Q^2). The inverted lifts with prescribed trace number O(Q). In odd characteristic, diagonalize the involution: inversion forces equal diagonal entries, and the off-diagonal product is prescribed (a norm equation in the nonsplit case). In characteristic two, use [[1,1],[0,1]]; the lower-left entry equals the trace, the diagonal difference equals the trace, and the determinant determines the remaining entry for nonzero trace. Trace zero contributes only identity for odd order. For a representative involution, divide O(Q^3) triples by the freely acting centralizer in PGL of size Theta(Q); there are boundedly many types. The fixed contribution is O(Q^-3).

The remaining automorphism type has Q=s^2 and is PGL-conjugate to sigma:x->x^s (semilinear Hilbert 90). Its centralizer in PGL is PGL_2(s), and in S has comparable size Theta(s^3). Every commuting conjugate beta yields beta*sigma of order dividing two in this fixed subgroup, injectively. Thus p_O=O(1/s), since the numerator is O(s^2) and class size Theta(s^3).

Inverted SL_2 lifts have form [[a,b],[c,a^s]], b^s=-b, c^s=-c. For fixed trace tau in F_s there are s choices of a and an anti-fixed line of size s for each of b,c. The determinant equation bc=aa^s-1 gives s-1 pairs for nonzero right side, 2s-1 for zero. Hence the exact count is N_s(tau)=s(s-1)+s*z_s(tau), where z_s(tau)=#{a:a+a^s=tau,aa^s=1}<=2 by a quadratic equation. This works in characteristic two too. There are O(s^2) choices per generator; dividing generating triples by the PGL fixed centralizer gives O(s^3) kernels. Five chords give O(s^-2). These bounds sum over all prime powers.

## Paired kernels of PSL_d(Q), all characteristics

For d>=3 there are at most |S|^2 kernels, dividing triples by free inner conjugation. In PGL_d(Q) there are O(d) involution types with class sizes O(Q^(d^2/2)), uniformly: split and nonsplit semisimple eigenspaces in odd characteristic, and Jordan type (2^j,1^(d-2j)) in characteristic two. Standard GL centralizer order formulas give the uniform constant, as the products of (1-Q^-i) are bounded below absolutely and there are at most two GL factors. Thus the involution fraction in S is O(d^2 Q^(1-d^2/2)). The paired contribution is O(d^10 Q^(3-d^2/2)), summable over d>=3 and integer Q>=2.

## Odd characteristic fixed kernels implemented by PGL involutions

Let t represent alpha. Each a_i t is PGL-conjugate to t because a_i is inverted and has odd order. If the PGL class size is Theta(Q^D), the number of fixed kernels of that type is O(Q^(4D-d^2+1)): choose three members of the class and divide by the freely acting PGL centralizer of t, of size Theta(Q^(d^2-D-1)). Constants are absolute.

For split t, choose a lift T with minus eigenspace dimension r<=d/2. The four plus eigenspaces of t and the a_i t intersect in an S-invariant fixed subspace, which must be zero. Thus 4r>=d. Put D=2r(d-r). A conjugate lift T' commuting linearly with T has minus dimensions a and b=r-a in the two blocks. Its block class exponent is C=2a(r-a)+2b(d-r-b). With L=D-C,

    4L-(4D-d^2)=(d-4r+4a)^2.

In particular L>=(4D-d^2)/4>=d^2/8. If T' anticommutes linearly with T, necessarily r=d/2, and T' is determined by one invertible off-diagonal r by r block, the other being its inverse. Then L=r^2=(4D-d^2)/4. Summing commuting and anticommuting counts and dividing by the S-conjugacy class (at least the PGL class divided by d) gives p_O=O(d(d+1) Q^-L_min). The combined exponent for five chords is <=1-L_min<=1-d^2/8, summable for d>=5. For d=3,r=1 the actual minimum L=2 gives exponent -2; for d=4,r=2 it is -3.

For d=4,r=1, the naive exponent is -1. Use T=I-2P and T'=I-2R with rank-one projections. Their product fixes a space of dimension >=d-2, so a projective order dividing a fixed odd prime gives actual order dividing it. The trace equals d-4+4tr(PR), in a bounded set. Write R=u*phi, fixing a normalized representative u of its image line and imposing phi(u)=1. If u and Pu are independent, the trace adds an independent linear condition on phi, leaving Q^(d-2) choices per line. Exceptional lines in ker P or im P number O(Q^(d-2)), with Q^(d-1) possibilities each. Hence O(Q^(2d-3)) choices, saving at least one exponent and yielding <=-2.

In the nonsplit case d=2r, T^2=lambda I for nonsquare lambda, V=F_(Q^2)^r, D=2r^2. A linearly commuting conjugate is F_(Q^2)-linear with eigenvalues +/-sqrt(lambda); its count is O((r+1) Q^(r^2)) by GL block centralizers. An anticommuting conjugate is Frobenius-semilinear with square lambda; normalize by an element of norm lambda and use matrix Hilbert 90, giving |GL_r(Q^2)|/|GL_r(Q)|=O(Q^(r^2)). Thus L_min>=r^2 and the exponent <=1-d^2/4, summable for d>=4.

These proofs cover all paired PSL kernels, all PSL_2 kernels, and odd-characteristic PGL-implemented fixed PSL kernels. They do not cover characteristic-two higher-rank fixed kernels, higher-rank graph/field automorphisms, or other Lie-type families. Combining with the alternating-tail draft for distinct primes yields strictly positive probability of eliminating this union and the abelianization; the expected number surviving in the union is finite. The full threshold remains open.

## Evidence

verify_linear_tail.py checks 77 trace fibers over quadratic extensions of prime fields through F_361 and 866475 integer exponent cases through dimension 300. These finite checks are not a proof of asymptotics. LinearTailArithmetic.lean isolates the arithmetic; kernel replay status must be checked separately. Prior art: White, https://www.math.kent.edu/~white/papers/autpsl2.pdf ; Guralnick et al., https://doi.org/10.4007/annals.2010.172.1315 ; Burness, https://ora.ox.ac.uk/objects/uuid%3A16f3af02-143c-46a3-a61c-49a9f0dea93f ; Guralnick and Robinson, https://arxiv.org/abs/2407.16926 . Novelty of the specific estimates is not established.

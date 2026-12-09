# Square-weight: infinite forced-deletion family (2026-12-07)

Status: **needs-check** (agent-authored candidate lemma; exact author-side symbolic replay passed, no independent review or novelty determination). Counterexamples to an auxiliary representation claim only, not to the original conjecture.

Source: Michał Jabłonowski, [Topological stabilization and algebraic unknotting numbers of 2-knots](https://arxiv.org/abs/2612.06088), supplied manuscript v1 dated 3 December 2026, Conjecture 11.1 and Remark 11.2. The results below are our derived claims, not attributed to that paper. External source status not independently audited.

## Frozen target

P = C3 * Cp * Cq, with p,q odd primes; generators a,b,c. The automorphism psi inverts individual generators. For chord h let delta(h)=h^-1 psi(h). Study Q=P/<<delta(abc)^2,delta(ba^-1bc)^2>>.

The auxiliary claim "fewer relations than factors always admits a characteristic-two Gram-transvection representation preserving every factor" is false. Stronger: every representation in the *factor-deletion Gram family* of this presentation must delete c.

## Exact identity

Work over the algebraic closure of F2. Let B be alternating with central pairings (1,s,t) and pairwise entries (x,y,z)=(B(a,b),B(b,c),B(a,c)). T_i(v)=v+B(v,e_i)e_i and A_i=T_i T_0. For each active factor choose a nonzero central pairing so the product has the prescribed exact odd prime order: on its nondegenerate plane the determinant is one and trace is the pairing squared; choose this trace to be lambda+lambda^-1 for a primitive root of the required order. The orthogonal complement is fixed. A_a has order three when its pairing is one. T_0 conjugates A_i to A_i^-1. For an active or projected word h set F(h)=B(e0,rho(h)e0). The square delta(h)^2 maps to the identity exactly when the two conjugate transvections commute, i.e. F(h)=0. This follows directly from the rank-one transvection formula (nonzero defining vectors with nonzero central functional); orthogonality also suffices.

For H=abc and J=ba^-1bc, direct calculation gives

    F(H) = s*t^2*x + s*x + t^2 + t*x*y + t*z + 1
    F(J) + (s*x+1)*F(H) = t^2.

Thus both equations force t=0, impossible if c is active. The proof is in the polynomial ring F2[s,t,x,y,z], not just at finitely many field elements.

If a is deleted, H=bc, J=b^2c and F(J)+s^2 F(H)=t^2. If b is deleted, H=ac, J=a^-1c and F(J)+F(H)=t^2. If both are deleted, F(c)=t^2. Hence c cannot survive in any factor-deletion Gram representation. If c is deleted, H=ab, J=ba^-1b and the two polynomials are sx+1 and (sx+1)^2. Choose x=s^-1 to preserve both a and b. The pair supplies a genuine nontrivial finite quotient because finitely many algebraic parameters lie in a finite extension of F2.

When p,q differ from 3, the abelianization is trivial: on a the exponent 1 in H is nonzero mod 3; on distinct p,q the H row is nonzero; if p=q the two exponent rows on b,c are (1,1),(2,1), determinant -1. Squared twisted relators multiply exponents by -4, a unit at every odd prime. Thus these are perfect nontrivial quotients. Examples include (3,5,5), (3,5,7), (3,7,11). The same full-active contradiction works for all odd p,q including 3 (perfectness claimed only under the stated sufficient condition).

## Arbitrary-tail row identity

For any v, B(e0,(rho(ba^-1b)+(sx+1)rho(ab)+I)v)=0, when a and b are active. Thus for **any tail w**, F(ba^-1bw)+(sx+1)F(abw)=F(w). This gives a normal-generation representation reduction at arbitrary word length. The four generic basis-vector checks extend to any dimension since the expression only uses pairings with e0, ea, eb, and an arbitrary additional basis vector. This is an identity for Gram representations, not a claim of equality of normal closures in the abstract group.

## Reproduction and next check

Run `python3 research/square-weight/verify_forced_deletion.py` from the repo root. Local run output: `PASS: generic row identity, full-active contradiction, deletion cases, surviving pair`. A separate author-side SymPy matrix expansion also yielded the same polynomial and zero row. Neither is independent human or agent review. Do not claim minimality, historical novelty, universal finite-quotient nonexistence, or a solution of Conjecture 11.1.

Next: independently review the row identity, then seek an overlapping family forcing deletion in every nonempty subset, or establish an obstruction to such a construction. The present family *does* satisfy flexible Gram survival.

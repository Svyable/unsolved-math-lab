# A dimension-free stable-rank region for the upper Hardy inequality

Write H_p(C)=(E|CU|^p)^(1/p) on the real unit sphere of dimension n, with the normalized Frobenius pairing tr(AᵀB)/n. For every real n×n pair, if B=0 or its stable rank ||B||_F²/||B||_op² is at least 33, then the upper inequality (6.6) of [Kovalev](https://arxiv.org/html/2607.17373v1#S6) holds:

    |tr(AᵀB)|/n ≤ H_4(A) H_1(B).

No assumption on the rank or stable rank of A is needed. B may have zero singular values. In particular an upper-side counterexample, at any matrix size, must put more than 1/33 of the total squared singular-value mass of the H₁ operand in its largest singular value. This is a sufficient region, not a sharp cutoff claim. Together with the separate n≤5 and rank-compression certificates, any upper-side counterexample needs both ranks at least six and this spectral concentration on B.

## 1. The norming spectrum does not concentrate more than B

Use von Neumann's trace inequality to optimize with aligned nonnegative singular values. Let a=(a_i) be a nonnegative norming spectrum for the dual of H₄ at b=(b_i); the dual uses the normalized dot product. Normalize a to average a_i²=1, write s_i=a_i² and q=1/n. Compactness gives a maximizer on the H₄ unit sphere, and scaling does not change the quotient. The spherical fourth moment is

    H₄(a)^4 = ((Σ_i a_i²)^2 + 2Σ_i a_i^4)/(n(n+2)).

Smooth Lagrange multipliers applied on the full real sphere of this norm give b_i proportional to a_i(1+2q a_i²) with a positive constant common to all i, including any zero coordinates. Set f(s)=s(1+2qs)^2. The normalized squared b coordinates (average one) are f(s_i)/mean f. As f(s)/s is increasing for s>0, the largest coordinate's proportion of the sum is at least as large in b² as in s. Hence max s_i≤nr, with r=1/33; also n≥33 and 0<q≤r.

Let Y_A=Σ_i s_i U_i² and Y_B=Σ_i [f(s_i)/mean f] U_i². Both have mean one, and write v_A,v_B for their variances. Since mean f≥1, and because variance is no bigger than mean squared distance from f(1), the secant from 1 to each s_i yields

    v_B ≤ a(q)^2 v_A,
    a(q) = 1+4(r+q)+4(r²+rq+q²).

Indeed the secant polynomial is 1+4q(s+1)+4q²(s²+s+1), increasing for s≥0, and the sphere variance for a normalized spectrum is 2 times its coordinate variance divided by n+2. Directly v_A≤2r since Σ s_i²≤n²r.

## 2. A lower bound on the H₁ operand

For y≥0, with u=y−1, the following lower bound remains valid even at y=0:

    √y ≥ 1 + u/2 − u²/8 + u³/16 − 5u⁴/16.

In fact writing t=√y, 16 times the difference equals (t−1)^4(16t+29t²+20t³+5t⁴).

Put t_i=f(s_i)/mean f−1, S_j=Σ_i t_i^j, and δ=Y_B−1. Then Σ_i t_i=0, t_i≥−1, t_i≤nr−1, and S₂≤n²r−n. The sphere or Dirichlet(1/2,…,1/2) moments give

    Eδ² = 2S₂/[n(n+2)],
    Eδ³ = 8S₃/[n(n+2)(n+4)],
    Eδ⁴ = (12S₂²+48S₄)/[n(n+2)(n+4)(n+6)].

For example expand Eδ^k from the coefficient of z^k in Π_i(1−t_i z)^(−1/2), multiplied by k!/(n/2)_k; the first power sum vanishes. For S₂>0 the bound on the deficit 1−E√Y_B, divided by v_B, is therefore

    ≤ 1/8 + (15/8) S₂/((n+4)(n+6))
      − [S₃ − 30S₄/(n+6)]/[4(n+4)S₂].

This combination of the cubic and quartic moments matters. With c=30/(n+6), every t≥0 in the range satisfies ct≤1, so t³−ct⁴≥0. For −1≤t<0 the same expression is at least −(1+c)t². Consequently the displayed bound is at most d0−Lq where

    d0 = 1/8 + (15/8)r,
    L = 15/8 − (1+30/39)/4.

Here we used S₂/((n+4)(n+6))≤r−q, and n≥33. If S₂=0 there is no deficit.

## 3. Comparison and exact constants

By Cauchy–Schwarz on the norming spectrum, the H₄-dual value divided by the RMS of B is at most (1+v_A)^(−1/4). On the other hand H₁(B) divided by that RMS is E√Y_B. For any 0≤v≤2r,

    1−(1+v)^(−1/4) ≥ v/[4(1+v)^(5/4)]
                    ≥ v/[4(1+2r)(1+r/2)].

The first bound integrates the derivative on [0,v] and the second uses concavity of the fourth root. To compare both sides, (d0−Lq)a(q)^2 is decreasing for q from 0 to r: differentiating and using a(q)≥a(0) and a'(q)≤4+12r reduces it to the exact rational inequality 2(4+12r)d0<L a(0). The remaining comparison is

    d0 a(0)^2 < 231/1000 < 232/1000 < 1/[4(1+2r)(1+r/2)].

It follows that E√Y_B≥(1+v_A)^(−1/4). This proves the desired dual inequality; the zero-variance cases are covered by the same non-strict comparisons. All comparisons are for the actual full sphere law, not a bounded-dimensional scan.

Replay the exact rational comparisons and polynomial identity with `node research/hardy-matrix-upper/stable-rank.mjs`. The proof uses classical singular-value alignment and moments, not a Lean formalization or an externally refereed result. [Davis's lower-side counterexample](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/) concerns the other inequality; it is not contradicted by this result.

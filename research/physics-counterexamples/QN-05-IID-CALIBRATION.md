# QN-05: Sharp logical-risk interval under iid depolarizing calibration

## Result

Use the five-qubit perfect code with one ideal stabilizer measurement and stochastic Pauli errors. Let p be the total one-site nonidentity rate, x=p/3 and q=1−p. The **reference** law Q is the product of (q,x,x,x) over all five sites. Admit every joint law P agreeing with Q on every proper site subset and on the full syndrome histogram. For 0≤p≤3/7, the exact range of entanglement infidelity for the weight-at-most-one correction is

    [ R_Q − 384 q x^4, R_Q + 1152 x^5 ],
    R_Q = 90 q^3 x^2 + 210 q^2 x^3 + 270 q x^4 + 198 x^5.

In fact the same decoder (the unique weight-at-most-one representative of each syndrome) is optimal at both endpoints. The universal minimax risk is exactly the upper endpoint. For 0≤p≤3/11 the same interval is also the exact range of known-law optimal risk, because the representative correction stays optimal for every admissible law. Even a decoder that knows the law cannot make its optimal risk identifiable from the calibration: two distinct attained optimal values are separated by exactly 384 x^4, at every p in this interval. The minimax miss relative to the product calculation is exactly 1152 x^5, not an order-p^4 increase. At p=0.1, the representative decoder's range is approximately [7.908148%, 7.955556%]; the iid value is 7.950815%.

## A coordinate system and syndrome redundancy

Work with Pauli words modulo phase over the alphabet {I,X,Z,Y}. Write A for the 243 words with no I. For a∈A, define d_a as the tensor product of the five one-site signed measures δ_(a_i)−δ_I. All laws with the given proper marginals have the unique form P=Q+Σ_(a∈A) u_a d_a. Indeed in the full nonidentity slice the coefficient u_a=P(a)−Q(a), and the zero delete-one marginals then determine all other values by recursively replacing any I by minus the sum of its three alternatives. Conversely each d_a kills proper marginals. Thus adding appropriate tensors to Q constructs the law on the entire alphabet, not only a support-count model.

The syndrome histogram is redundant in this code. In general each stabilizer is a linear combination of the generators over F₂ and indexes a character of the syndrome; its expectation depends only on its physical sites of support. For these generators (XZZXI, IXZZX, XIXZZ, ZXIXZ), every nonidentity stabilizer has weight four. This follows by taking their 15 products or by the replay's independent check that each of the 243 tensors has zero sum on every syndrome. In particular the considered family neither changes the observed syndrome histogram nor assumes the errors are globally iid.

## Sharp bounds for the representative decoder

Fix the weight-at-most-one correction and let the failure indicator be that the residual commuting Pauli is a nontrivial logical operator. Label its class by commutations with XXXXX and ZZZZZ. A complete finite certificate, in pauli-biased.mjs, enumerates the 1,024 words and computes the success class in each syndrome. Contributions of d_a to risk are −c_a where c_a=4 (198 words) or 8 (45 words). Hence R(P)=R_Q−Σ c_a u_a and Σ c_a=1152. Since all full-support probabilities are nonnegative, u_a≥−x^5, giving the upper bound, attained by putting u_a=−x^5 everywhere.

For the lower bound, every word b with exactly one I obeys Σ_(a extending b) u_a≤q x^4 by positivity of P(b). Give each of these 405 inequalities weight 24/5 if all three extensions have c_a=8, and 4/5 otherwise. There are 15 of the first type. Exact incidence check: a word with c_a=4 has no deletion of the first type, and a word with c_a=8 has exactly one. Consequently these weighted inequalities sum to Σ c_a u_a≤384 q x^4. Equalities are all attained by choosing u_a=q x^4/3 everywhere.

For uniform u, a word of weight w has P(e)=q^(5−w)x^w+u(−3)^(5−w). For p>0, write z=q/x≥4; divide by x^5. At the upper endpoint the expression is z^k−(−3)^k, at the lower it is z^k+(z/3)(−3)^k, where k=5−w. Each expression is nonnegative (for odd k at the lower endpoint use z^(k−1)≥3^(k−1)). Proper marginals fix normalization. The case p=0 is the identity law.

## Known-law and universal optimality

For each syndrome and each of the three competing residual classes, the difference between masses of the representative class and that competitor under Q, in units x^5, is the same polynomial for that syndrome type (the replay verifies all 48 comparisons):

    syndrome zero: g0(z) = (z−1)^3(z²+3z+6) = z^5−10z²+15z−6;
    other syndrome: g1(z) = (z−1)^3(z+1) = z^4−2z³+2z−1.

At the upper endpoint the differences are g_j(z)−g_j(−3), and at the lower endpoint they are g_j(z)+(z/3)g_j(−3). The values at −3 are −384 and 128, respectively. For z≥4, g1(z)≥135 and g0(z)/z≥27·7>128. All four comparisons are nonnegative. Thus the representative correction is Bayes-optimal at both endpoints (and Q). This proves attainment by the known-law optimal decoder at both endpoint laws. To show nothing falls below the lower endpoint for p≤3/11, start at the upper endpoint and put U_a=u_a+x^5=P(a)≥0. Every weight-four row has Σ_(a extending b) U_a≤qx^4+3x^5=x^4. Summing the rows, each a occurs five times, so Σ U_a≤81x^4. For a single tensor d_a the replay bounds its effect on any representative-minus-competitor bin gap below by −4 in syndrome zero and −2 otherwise. Thus relative to the upper endpoint a zero-syndrome bin gap can drop at most 324x^4, and every other bin gap at most 162x^4. When z≥8, g0(z)/(z+3)≥z(z−1)^3≥2744 and (g1(z)−128)/(z+3)≥(3087−128)/11>162. The second ratio is increasing because (z−1)^3, (z+1)/(z+3), and −128/(z+3) are increasing for z≥8. Since 1/x=z+3, all gaps stay positive. Hence the representative decoder is optimal throughout this smaller interval. For 3/11<p≤3/7 we have not ruled out a third law with known-law optimal risk below the representative lower endpoint.

Any syndrome-conditioned CPTP recovery is covered: with logical Kraus matrices K_j its entanglement-fidelity coefficients are f_L=Σ_j |tr(K_j L)|²/4 for residual Paulis L. Pauli Hilbert–Schmidt orthogonality and trace preservation give f_L≥0 and Σ_L f_L=1. Its contribution is a convex combination of the four bin masses and cannot exceed the largest. Therefore no common recovery beats the upper endpoint Bayes risk, and the representative decoder attains it uniformly.

## Replay, related work, and scope

From repository root: `node research/physics-counterexamples/pauli-biased.mjs`. It checks the complete finite certificates, then checks the two extremizers, bin dominance, delete-one marginals, and objective values on 116 exact rational rate cases. The polynomial identities and inequalities establish the continuum interval; sampling is a regression check only. No hardware, circuit-noise, external referee, or novelty claim.

[Wagner et al., Optimal noise estimation from syndrome statistics of quantum codes](https://arxiv.org/abs/2010.02243) explicitly treats identifiable noise on the five-qubit code under structural assumptions. [Wagner et al., Pauli channels can be estimated from syndrome measurements](https://quantum-journal.org/papers/q-2022-09-19-809/) proves identifiability under an interaction-order condition. [Learning logical Pauli noise in quantum error correction](https://arxiv.org/abs/2209.09267) likewise gives sufficient structured-noise assumptions. Our full-order correlation is not guaranteed to satisfy those assumptions. [Laflamme et al., Perfect Quantum Error Correcting Code](https://arxiv.org/abs/quant-ph/9602019) supplies the code, not the stated optimization bounds.

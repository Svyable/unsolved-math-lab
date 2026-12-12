# QN-07: A seventh-order minimax penalty and a sixth-order tie-breaking trap on the Steane code

Use one ideal syndrome measurement on the Steane [[7,1,3]] code. For x=p/3 and q=1−p, uncertainty ranges over all stochastic Pauli laws whose proper site marginals and full syndrome histogram match the iid reference (q,x,x,x)^7. Write R_Q for iid optimal entanglement infidelity. Then, for 0≤p≤p_*≈0.4304891,

    universal minimax logical infidelity = R_Q + 14592 (p/3)^7.

A minimax recovery corrects each syndrome to one of the iid-optimal residual Pauli classes chosen uniformly. There are 22 syndromes with a unique choice and 42 with three. For comparison, choosing the lexicographically first of the iid-optimal classes, also Bayes-optimal under the reference, can incur an excess of at least 18(1−p)(p/3)^6 on the same calibration. The distinction concerns excess above the iid optimum, not the leading logical error itself.

## Code and calibration

On sites i=1,…,7 identify a site by the nonzero three-bit column i. Three X checks and three Z checks are indexed by the three coordinate functions on these columns, with each check supported on the four columns on which its coordinate equals one. Logical X and Z are the all-X and all-Z words. For each syndrome, use the two commutation bits with those words to label the four residual classes (adding a fixed syndrome correction just permutes the labels). The first bit is commutation with all-X and the second with all-Z. Bit order, group phases, and exactly which logical tie is chosen matter for the deterministic witness below. See [Steane's code construction](https://arxiv.org/abs/quant-ph/9601029).

The QN-05 coordinate argument extends verbatim to seven sites. Write P=Q+Σ_a u_a d_a, where a runs over the 3^7 full-support words and d_a=⊗_i(δ_(a_i)−δ_I). On a word e having only I or a_i at each site the sign is (−1)^(7−wt(e)); off that cube it is zero. The coordinates u_a are uniquely given by the full-support masses minus x^7. Every nonidentity stabilizer has support of size less than seven: in the CSS description the X- and Z-supports are weight-four hyperplane complements, and their union has size at most six. The syndrome-character argument then ensures that matching all proper marginals also fixes the *whole* syndrome histogram. The replay independently checks this for each tensor cube.

## Sharp minimax proof

The script enumerates the weight polynomials of all 256 syndrome/class bins. Use maximal polynomial in descending z=q/x degree to identify the eventual iid-optimal class(es) at each syndrome. All these choices are iid-optimal in the stated interval, as the inequalities below show. For the recovery uniform on those classes, write c_a for the change of success probability per unit d_a. The certificate computes the following **tripled** values and multiplicities:

    3c_a :  12    24    36   48   72  144
    count:1428   378   168  168   42    3.

In particular c_a>0 and Σ c_a=14592. Positivity on each full word requires u_a≥−x^7, so this recovery has worst risk no larger than R_Q+14592x^7. Equality is attained by choosing u_a=−x^7 for every a, provided the resulting law is admissible. With k identities its mass is x^7[z^k−(−3)^k], nonnegative for z≥3. Both observed data sets are unchanged.

Under the reference the mass gap (in units x^7) between any selected class and any nonselected one is one of four polynomials. Listed as coefficients of descending powers, these are

    G0:  1,0,0,-7,21,-42,42,-15
    G1:  0,1,-3,4,-2,-3,5,-2
    G2:  0,1,0,1,-8,3,8,-5
    G3:  0,0,1,-1,-2,2,1,-1.

For the proposed least-favorable law the gaps become G_j(z)−G_j(−3). The selected classes remain tied when there is more than one, since they have identical polynomials. Every G_j is strictly increasing on z≥3, as the coefficients of the positive powers after shifting z↦z+3 certify. For G0,G2,G3 the comparisons already hold at z=7/2. There is a unique z_*∈(7/2,4) with G1(z_*)=1792=G1(−3). Set p_*=3/(3+z_*). For z≥z_* the uniform rule is therefore Bayes-optimal also at this specific admissible least-favorable law, proving minimax. The standard per-syndrome Pauli fidelity calculation of QN-05 covers arbitrary CPTP decoders, not only randomized Pauli corrections. The case p=0 follows directly.

For completeness R_Q has coefficients [0,0,147,693,2226,3822,3675,1725] in the basis q^(7−w)x^w.

## Deterministic tie-breaking counterexample

Choose the smallest numerical two-bit label among eventual iid-optimal classes for each syndrome. Let a=YYXYXXX in increasing site order. The replay verifies the d_a coefficient of the *failure* objective is +18 for this tie policy. Take u_a=q x^6, all other coefficients zero. Nonnegativity holds: any negative atom of the signed cube has even weight, highest six, and the reference masses decrease with weight when q≥x, so the reference mass on every negative atom is at least qx^6. This gives the claimed sixth-order increase. Conversely any bounded loss in this finite code changes by at most a code-dependent multiple of x^6: put U_a=P(a)≥0, apply the weight-six rows Σ_(a extending b) U_a≤qx^6+3x^7=x^6 and sum, obtaining Σ U_a≤3^6 x^6. Then Σ|u_a|≤3^6 x^6+3^7x^7 and each cube has absolute sum 2^7. Thus the lexicographic rule's worst excess is genuinely of order p^6 as p→0, versus exact order p^7 for the minimax recovery. This is a counterexample to the claim that an arbitrary Bayes-optimal iid tie policy is equally robust to unobserved full-order noise. It does not assert every deterministic tie policy fails this way.

## Replay and scope

Run `node research/physics-counterexamples/steane-calibration.mjs`. It checks all 16,384 Pauli words, 2,187 perturbation cubes, the exact shifted polynomials, the deterministic witness, and 54 exact rational-rate regressions. Arithmetic and proof are separate from a hardware noise model, finite-shot syndrome estimation, or a fault-tolerance threshold. [Wagner et al.](https://arxiv.org/abs/2010.02243) address identification under structural noise assumptions and explicitly consider the Steane code; here full-order joint noise is admitted. No priority, Lean, or external referee claim.

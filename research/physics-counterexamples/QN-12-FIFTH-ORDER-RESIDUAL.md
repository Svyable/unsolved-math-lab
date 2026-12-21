# QN-12: Full syndrome calibration leaves an exact fifth-order penalty

On the [[5,1,2]] example of [QN-11](QN-11-GENERAL-LEADING-CALIBRATION.md), require both every proper Pauli marginal and the complete ideal syndrome histogram to match iid depolarizing noise of rate p. For one ideal syndrome round, stochastic Pauli errors and squared-trace logical entanglement fidelity as in QN-11, the exact result is

    R_minimax = R_Q + 512 (p/3)^5,     0 ≤ p ≤ 3/20.

Thus the histogram suppresses but does not remove the penalty. The very same compatible law attains the displayed infidelity even for recovery told its law. This is a finite-channel result, not a hardware, repeated-measurement, priority, external-review or Lean claim.

## Exact upper certificate

Use the QN-11 generator and logical strings. Let x=p/3, q=1−p and, for p>0, t=q/x. For each full-support word a write U_a = x^5 u_a. Proper marginal matching means

    P−Q = x^5 Σ_a (u_a−1) d_a,
    d_a = ⊗(δ_(a_i)−δ_I).

Each full-support stabilizer g gives the exact equation Σ_(a anticommutes locally everywhere with g) u_a = 32. Let m(a) be the number of these six equations containing a. For each syndrome take the decoder uniform over the lexicographically largest iid count vectors (weights 0 through 5). Define c_a as minus the total success coefficient of this decoder on d_a. The verifier shows

    c_a ≤ m(a) for every a;      Σ_a c_a = −320.

Since u_a≥0 and the six equations each have right-hand side 32, this decoder's excess is at most x^5 (6·32+320). It is iid optimal throughout the stated range by the exact polynomial check below.

## Matching compatible law

Index the 243 words by their base-three digits, least significant site first, alphabet X,Z,Y. In the stabilizer order obtained by increasing generator-subset bit mask, label the six full-support equations 0,…,5. Let u_a=0 if c_a≤0. When c_a=2 take u_a=8. When c_a=1 take u_a=4 if its sole equation is 0 or 1, and u_a=6 otherwise. The verifier checks that these are all the positive cases, c_a=m(a) for those cases, and every full-support equation sums to exactly 32. The witness therefore attains the upper certificate.

To check nonnegativity, for each physical error e with j identity sites, the normalized mass is `t^j+Δ_e`, where Δ_e is an integer sum of the cochain coefficients. Check at t=17; every `t^j` is nondecreasing thereafter. Total mass and all proper marginals follow from the tensor expansion; the syndrome equations were checked above. The threshold t≥17 is equivalent to p≤3/20. At p=0 the model is the zero-error law and the formula holds directly.

To check Bayes optimality, compare each iid-preferred logical class with each alternative in its syndrome. For the witness (and separately for the iid law) their mass difference, divided by x^5, is a polynomial in t with integer coefficients. Substitution t=17+s gives nonnegative coefficients in s for all comparisons. This proves the claim for the entire real interval, including ties, so no numerical optimization is used. The iid optimal success probability is `q^5+11q^4x+22q³x²+54q²x³+97qx⁴+71x⁵`. The lower bound applies to arbitrary syndrome-conditioned CPTP recovery by the logical-Pauli reduction in QN-11.

Replay: `node research/physics-counterexamples/five-qubit-fifth-order.mjs`. The verifier reconstructs all integer coefficients directly from Pauli letters, checks all physical atoms, and proves the comparison polynomials nonnegative. As in [Wagner et al.](https://arxiv.org/abs/2010.02243), structural assumptions matter for identifiability; this result is for unrestricted joint laws inside the stated calibration set.

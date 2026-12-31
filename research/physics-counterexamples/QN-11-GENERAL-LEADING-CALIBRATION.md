# QN-11: A general leading-order calibration test

For any fixed [[n,k]] stabilizer code with n≥2, consider one ideal syndrome measurement, stochastic Pauli noise, and logical entanglement infidelity. The reference law Q is independent depolarizing with one-site weights (q,x,x,x), x=p/3, q=1−p. All proper site marginals match Q. Either require the full ideal syndrome histogram to match Q as well or do not supply that extra calibration; in both cases the recovery sees the syndrome of the individual error.

**Theorem.** The worst compatible minimax excess over reference Bayes risk has the form

    R_minimax − R_Q = C x^(n−1) + O(x^n),  x→0,

where C≥0 is the value of the explicit rational packing-and-decoding LP below. In particular there is a simple decoder certificate exactly when the order-(n−1) term is absent. In a concrete distance-two [[5,1,2]] code the full syndrome histogram changes C from **12 to 0**, even though all proper marginals already agree. This is not a repeated-syndrome or device claim.

## 1. Leading noise polytope, including full-support stabilizers

Represent full-support Pauli words by a; put d_a=⊗(δ_(a_i)−δ_I) and U_a=P(a). The proper-marginal condition is equivalent to

    P−Q = Σ_a (U_a−x^n) d_a.

Indeed the right side has all proper marginals zero and agrees with P−Q on every full-support word. Delete-one cancellation then determines all other entries downward in weight. Nonnegativity says U_a≥0; for each fixed all-nonidentity pattern on n−1 sites, the sum of U_a over the three completions is at most x^(n−1), since its marginal mass is x^(n−1).

A character of the syndrome group is commutation sign with a stabilizer g. On d_a, its sum is the product over sites of (the local sign on a_i minus one). This vanishes unless g has full support and a_i anticommutes with g_i at **every** site, in which case it equals (−2)^n. Thus matching the whole histogram adds precisely

    Σ_{a locally anticommutes everywhere with g} U_a = 2^n x^n

for each full-support stabilizer g. The other characters are already fixed. If the histogram is calibrated, call a word *allowed* when it is not in any of these forbidden sets. If it is not calibrated, every word is allowed.

Define the limiting packing set K by variables v_a≥0, v_a=0 on forbidden words, and one row Σ v_a≤1 per all-nonidentity one-hole pattern. The exact scaled vector U_a/x^(n−1) differs from a point in K by O(x) in total variation of the coordinate vector: deleting every forbidden coordinate works since each such coordinate is ≤2^n x. Conversely for every v∈K choose

    U_a = x^n + q x^(n−1) v_a.

This meets all histogram constraints when imposed. It realizes an actual physical probability law for q≥3x: the perturbation at an error with j identity sites has sign (−1)^j and magnitude at most q x^(n−1)·3^(j−1) for j≥1, because its completion set splits into that many one-hole rows. If j is odd this is ≤q^j x^(n−j), the available reference mass; even j and full support cause no negative atoms. Thus K is the uniform O(x) leading approximation, with an explicit lift for every point.

## 2. Leading decoder LP and vanishing certificate

For syndrome s and logical Pauli class l let b_(s,l,w) count weight-w errors. The independent reference masses are Σ_w b_(s,l,w)q^(n−w)x^w. Let T_s be the classes whose **truncated** count vector at weights 0 through n−2 is lexicographically maximal (low weight first). Any other correction is uniformly dominated for small enough x: a strict discrepancy at some w≤n−2 beats perturbations O(x^(n−1)) uniformly over compatible laws. This explains why it is in general wrong to keep only complete iid-optimal ties.

For l∈T_s set

    α_(s,l) = b_(s,l,n−1) − max_{l'∈T_s} b_(s,l',n−1) ≤ 0.

Let D_(s,l,a) be the sum of d_a in that syndrome/logical bin. If the recovery chooses corrections with probabilities π_(s,l) supported on T_s, its scaled excess relative to reference Bayes risk, uniformly in the calibrated law, is

    −Σ_(s,l) π_(s,l) [α_(s,l) + Σ_a D_(s,l,a) v_a] + O(x).

The uniform error follows from the compact packing-set approximation, from q=1+O(x), and from the remaining reference coefficient being order x^n. General CPTP recovery does not improve this game: after ideal syndrome projection and transport to the logical code space, expand Kraus operators in the logical Pauli basis. Trace preservation makes the sum of squared coefficient magnitudes one, and entanglement fidelity against a specific logical Pauli error picks out precisely its squared coefficient. Thus a probability vector over Pauli corrections represents an arbitrary recovery's fidelity for every law, and every probability vector can be realized.

Taking the minimax value and using finite-dimensional bilinear minimax equivalently gives the rational LP

    maximize Σ_s z_s
    over v∈K and real z_s, subject to
    z_s ≤ −α_(s,l)−Σ_a D_(s,l,a)v_a for all l∈T_s.

The baseline v=0 shows C≥0. Further, **C=0** if and only if there is a decoder supported on α=0 classes for which Σ_(s,l)π_(s,l)D_(s,l,a)≥0 on every allowed cube a. Necessity: evaluate the minimax decoder at v=0 and at each feasible unit vector e_a. Sufficiency: use nonnegative v in the linear loss, and v=0. This gives a code-level O(x^n) test without solving the full finite-rate decoder problem.

## 3. Explicit example where histogram calibration is decisive

Take generators `ZIYIZ, IXIYI, XIXII, IZXXX` and logical axes `IIXYY, XIXYZ`. The verifier checks independence, commutation and exact distance two. There are six full-support stabilizers; imposing their histogram constraints leaves 99 of 243 leading cubes. In syndrome bins, the decoder uniform on classes of maximal weight-(n−1) coefficient among T_s has nonnegative success gain for every allowed cube. Therefore C=0 with the histogram.

Without the histogram, take v_a=1 at the base-three word indices

    6,13,23,30,43,53,84,114

(with site 0 the least significant digit and letters X,Z,Y encoded as 0,1,2), and zero elsewhere. Each one-hole row uses at most one of these words. Evaluating all leading Bayes bins gives C≥12 by this single witness. For the upper bound, the same uniform decoder has positive single-cube costs at 28 words. The following twelve one-hole rows, given by their intersection with those 28 words, each with unit weight, dominate all its costs:

    (6,7,8) (6,15,24) (30,31,32) (30,39,48)
    (13,94) (23,104) (84,85,86) (84,93,102)
    (114,115,116) (114,123,132) (43,124) (53,134).

They give a matching upper bound 12. Thus omitting the syndrome histogram causes an exact leading penalty 12(p/3)^4+O(p^5), while retaining it suppresses the penalty to O(p^5). These are not claims about the fifth-order coefficient.

Run `node research/physics-counterexamples/leading-order-calibration.mjs`. The integer replay covers all physical Pauli errors and all 243 full cubes, the one-hole primal and dual, and three rational physical-law nonnegativity tests. Related primary background: [Wagner et al. on syndrome identifiability for structured noise](https://arxiv.org/abs/2010.02243) and [Fletcher, Shor, and Win on channel-adapted recovery](https://doi.org/10.1103/PhysRevA.77.012320). The statement allows unrestricted correlations consistent with its calibration conditions and is not a contradiction of model-specific identifiability. No Lean, priority or external-review claim.

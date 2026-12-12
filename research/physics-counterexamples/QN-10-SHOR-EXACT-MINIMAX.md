# QN-10: Sharp Shor minimax risk from proper-marginal calibration

For the nine-qubit Shor code, let Q be iid depolarizing noise with x=p/3 and q=1−p, and let the admissible stochastic Pauli laws match every proper site marginal of Q. The full ideal syndrome histogram is then automatically fixed, as shown in [QN-09](QN-09-SHOR-UNAVOIDABLE.md). For one ideal syndrome measurement and logical entanglement infidelity, the exact universal minimax risk is

    R_Q + 24160 x⁸ − 6144 x⁹              (0≤p≤3/7),

where R_Q is the known-law Bayes risk of Q. Uniform tie-breaking among the iid-optimal logical corrections is minimax. An explicit least-favorable law attains the same penalty even if its distribution is revealed to the decoder. This sharpens the prior eighth-order example.

## 1. The calibration fiber is a packing polytope

For each full-support Pauli word a, write U_a=P(a) and d_a=⊗(δ_(a_i)−δ_I). The proper-marginal constraints are equivalent to P−Q=Σ_a(U_a−x⁹)d_a. Indeed the displayed tensors have those zero marginals and match the difference on the full-support words; delete-one cancellation then shows equality successively on words with one, two, or more identities.

For one identity, nonnegativity prescribes Σ U_a≤x⁸ over the three completions (because q+3x=1). These and U_a≥0 are all the constraints when q≥4x. In fact for a word e with k identities the assigned mass is

    q^k x^(9−k) + (−1)^k [ Σ_(a extends e) U_a − 3^k x⁹ ].

For even k≥2 it is nonnegative using q≥3x. For odd k≥3, the sum is at most 3^(k−1)x⁸ by partitioning into one-hole rows. At the stated rates, q≥4/7 and 3x/q≤3/4, hence (3x/q)^(k−1)≤9/16≤q; the bound on the sum is therefore at most the iid term. Normalization is automatic. At p=0 the only law is all identities.

## 2. Exact upper certificate and a least-favorable law

Average the law over block permutations, site permutations within blocks, and the local phase swaps X↔Y on any even subset of each block (I,Z fixed). These maps preserve the stabilizer group, permute observations, and carry iid-optimal decision sets to iid-optimal decision sets. To see the phase-swap assertion, the supports it adds in the Z component of an X-type generator meet each involved block in an even number of sites and are therefore Z-type stabilizers. The full X logical axis changes only by such stabilizers, and the full Z axis is unchanged. Thus the iid uniform-tie rule has unchanged risk under averaging. The action is transitive on the full-support words of each of 35 orbit types. For a block with no Z, label it 0 or 1 according to the parity of its Y count; with one, two, or three Z, label it 2, 3, or 4 respectively. With at least one Z, a phase swap at a Z site can compensate parity without changing the word there, so all X/Y choices belong to the same type. Sort the three block labels to name the orbit.

Write u_i=U_a/x⁸ on orbit i. The one-hole inequalities reduce to 45 distinct rows A u≤1, and u≥0. Counting syndrome/logical bins gives the exact excess risk for the iid uniform tie rule in the form

    x⁸ Σ_i c_i u_i − 6144 x⁹.

In the grouped calculation *each* of the two iid-optimal corrections of a tied syndrome has the same response to each orbit (so no averages with denominators are needed). The replay gives each c_i by taking minus the sum of the cube coefficients in the chosen optimal bin of every syndrome, including its orbit multiplicity. The subtraction is Σ c_i=6144.

A feasible packing u has the following nonzero entries; unlisted entries are zero.

| Orbit | 000 | 001 | 002 | 003 | 012 | 014 | 112 | 113 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| u | 1/4 | 1/2 | 1/4 | 1/2 | 1/2 | 1 | 1/4 | 1/2 |

The dual weights below are on one-hole rows in which the listed orbit occurs once per appearance. The exact checker independently reconstructs each row and verifies that these nonnegative weights dominate c coordinatewise.

| Completions | Dual weight |
|---|---:|
| 000,001,002 | 1408 |
| 002,002,003 | 2752 |
| 003,003,004 | 2080 |
| 001,011,012 | 512 |
| 012,012,013 | 7232 |
| 013,013,014 | 3872 |
| 004,014,024 | 544 |
| 112,112,113 | 3456 |
| 113,113,114 | 1728 |
| 014,114,124 | 576 |

Both objectives equal 24160, proving the upper guarantee for the iid rule. The chosen u gives a physical law by §1. To show the lower guarantee against every recovery, its iid-optimal classes must still be Bayes-optimal. With z=q/x, scale each iid and perturbed bin gap by 4/x⁹; these are integer polynomials in z. For each syndrome, and each iid-optimal versus nonoptimal bin, both polynomials have nonnegative coefficients in z−4. Their minimum constant terms are 13500 and 14588 respectively. Hence no other bin overtakes; the tied bins also stay tied. For a revealed stochastic Pauli law, the optimal conditional entanglement fidelity is the largest posterior logical Pauli probability: expanding Kraus operators in the Pauli basis gives four nonnegative weights summing to one by trace preservation, so the fidelity is a convex combination of those probabilities, maximized by Pauli correction. Summing over syndromes proves the minimax lower bound even against arbitrary CPTP recovery conditioned on the ideal syndrome.

## Reproduction and scope

Run `node research/physics-counterexamples/shor-exact-minimax.mjs`. The verifier enumerates all 262,144 error words, all 19,683 signed tensor cubes, and all one-hole rows. It verifies the exact rational primal and dual objectives, the shifted integer polynomial coefficients, and three exact physical-law Bayes anchors, including the end of the proved rate interval. No LP solver is required to rerun it. See [Shor's original code](https://doi.org/10.1103/PhysRevA.52.R2493) and [Wagner et al.](https://arxiv.org/abs/2010.02243) for syndrome identification under structurally restricted noise. This theorem allows calibrated higher-order correlations, assumes ideal one-round syndrome extraction, and makes no prediction about devices or repeated rounds. It does not claim a solution above p=3/7, novelty over all literature, external referee review, or Lean verification.

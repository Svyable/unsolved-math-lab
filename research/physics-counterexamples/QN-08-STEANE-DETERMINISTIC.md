# QN-08: Exact deterministic derandomization of the Steane minimax decoder

This resolves the follow-up to [QN-07](QN-07-STEANE-TIES.md): the sixth-order failure of the lexicographic tie policy does **not** mean this code needs randomized recovery. The deterministic policy below has **exactly the same entanglement infidelity** as uniform iid-optimal tie-breaking under every compatible noise law, not just the same asymptotic behavior or the same worst case. In particular it attains the exact universal minimax value R_Q+14592(p/3)^7 on the entire proven low-rate interval p≤p_*≈0.4304891.

## A short deterministic rule

Keep QN-07's syndrome numbering s=8x+z, where x is the XOR of the site columns carrying an X component and z the corresponding XOR for Z. For the 22 unique iid-optimal syndromes choose the unique optimum. The remaining 42 have distinct nonzero x,z. Interpret x,z as elements of GF(8) using the polynomial basis (1,t,t²), with t³+t+1=0, and form r=z/x. Choose the following absolute two-bit commutation label, as defined in QN-07:

    r                2  3  4  5  6  7
    output label     3  3  2  2  1  1

Applying the inverse of a representative Pauli with the stated syndrome and label implements the correction. The rule is equivariant under the site permutation that multiplies each nonzero site label by t. The six rows of mixed syndrome orbits have representatives s=10,…,15 because scaling x to 1 leaves r=z/x unchanged.

## A policy equality on the entire compatible set

On syndrome s let L_s be the set of iid-optimal labels, and let J_s(l;a) be the signed d_a mass of logical class l within syndrome s. The finite certificate checks the exact identity for **all** 3^7 tensor cubes:

    Σ_s J_s(chosen(s);a) = Σ_s (Σ_(l∈L_s) J_s(l;a)) / |L_s|.

Both rules have the same risk at the iid reference (they always choose among tied optimum classes). Every law on its proper-calibration fiber differs from the reference by a linear combination of these cubes, so the equality transfers to every such law. No exchangeability hypothesis is used. The identity more generally says that the difference in success of these two specified policies is determined by the proper marginals, even outside the iid matching fiber.

The deterministic success coefficients have histogram {4:1428, 8:378, 12:168, 16:168, 24:42, 48:3}, exactly as for uniform ties. This is also optimal for the minimum success coefficient among **all deterministic iid-optimal tie policies**, not only the cyclic policies. Take the 1,428 cubes where uniform ties give coefficient four. For each syndrome, the sum of J_s(l;a) over those cubes is independent of which l∈L_s is chosen; the replay checks this equality. Hence any such policy has total 5,712 over those cubes, so its smallest coefficient is at most four.

As a finite classification in the cyclic family, 510 of the 729 policies have nonnegative coefficients at every cube, so each attains the same sharp minimax risk in QN-07's interval, and 90 of these match the uniform rule's risk at every compatible law. This is not a classification of noncyclic policies. The previously given lexicographic counterexample remains valid.

Replay: `node research/physics-counterexamples/steane-deterministic.mjs`. The exact check rebuilds the code from the parity columns and enumerates 16,384 physical words, 2,187 perturbation cubes, and 729 cyclic policies. See [Steane](https://arxiv.org/abs/quant-ph/9601029) for the code and [Wagner et al.](https://arxiv.org/abs/2010.02243) for structured-noise syndrome identification. This is an ideal-code theorem, not a hardware, priority, external referee, or Lean claim.

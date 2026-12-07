# QN-06: Exact five-qubit minimax decoder and transition

Continue the ideal-syndrome five-qubit model of [QN-05](QN-05-IID-CALIBRATION.md). The one-site nonidentity rate of the iid reference is p, each of the three nonidentity probabilities is x=p/3, and q=1−p. Nature may choose any stochastic Pauli law matching every proper site marginal and the full syndrome histogram of that reference. Allow arbitrary syndrome-conditioned CPTP recovery and measure logical entanglement infidelity.

For the full usual depolarizing range 0≤p≤3/4, the exact universal minimax value is

    R_Q + 9 x^5 min{128, (z−1)^3(z+1)},   z=q/x,
    R_Q = 90q^3x^2 + 210q^2x^3 + 270qx^4 + 198x^5.

At p=0 take value 0. The switch occurs at the unique z_*∈(3,4) satisfying (z_*−1)^3(z_*+1)=128, or p_*=3/(z_*+3)≈0.4312864. Below the switch, correct by the weight-at-most-one representative of the syndrome. Above the switch, still correct the zero syndrome by identity; for every nonzero syndrome choose its weight-one representative with probability 2/5 and each other residual logical Pauli with probability 1/5. The latter decoder has exactly the same risk at **every** admissible joint law, not just product or symmetric ones. Either decoder is optimal at the switch.

## Equalizer from a finite identity

Use the tensor-cube decomposition P=Q+Σ_a u_a d_a of QN-05, at the 243 full-support Pauli words. Let A be the joint probability of the representative class for syndrome zero, B the sum of representative-class probabilities over all syndromes, and H the zero syndrome probability. The finite certificate of QN-05 gives a change c_a∈{4,8} in B per unit d_a. A separate exact identity checked cube by cube in this replay: the change in A is −c_a/4. Also H is pinned by calibration. The randomized rule above is a mixture, with weight 1/5, of the representative decoder, and with weight 4/5 of the decoder that keeps identity on syndrome zero but is uniform on the logical classes of each nonzero syndrome. Its success is therefore

    (4A+B+1−H)/5.

The per-cube coefficient is zero. This proves calibration invariance without assuming exchangeability or independence of the underlying physical noise.

## Least-favorable law and proof of sharpness

Let g0(z)=(z−1)^3(z²+3z+6) and g1(z)=(z−1)^3(z+1). The QN-05 bin counts say the representative gap over each of the other three classes, in units of x^5, is g0 at syndrome zero and g1 otherwise. For a uniform perturbation u_a=−h x^5 the gaps become g0(z)+384h and g1(z)−128h. Choose h=min(1,g1(z)/128). Each word with k identities has probability x^5[z^k−h(−3)^k]. This is nonnegative: for odd k it is immediate. For even k=0,2,4, if z≥3 use h≤1. If 1≤z≤3, use h≤(z/3)^4, because g1(z)/z^4=(1−1/z)^3(1+1/z) is increasing on z≥1 and g1(3)/3^4=32/81<128/81. All proper marginals and the syndrome histogram are unchanged. In particular this is an admissible least-favorable candidate on the entire claimed interval, including p=3/4.

At z≥z_* the representative is optimal for this law. For any admissible law, u_a≥−x^5 and c_a>0 show the representative decoder has risk at most its risk at this least-favorable law. At z≤z_* the three competitor gaps at every nonzero syndrome vanish, so all four corrections there are Bayes-optimal under the chosen law. Identity is optimal at syndrome zero. Thus the equalizing decoder is Bayes-optimal at one admissible law and has the same risk on the entire ambiguity set, which proves it minimax. Arbitrary CPTP recovery cannot do better at a fixed law: the Pauli entanglement-fidelity coefficients in each syndrome are nonnegative and sum to one, so the attained fidelity is at most the largest bin mass, as in QN-05. The least-favorable risk is R_Q+1152h x^5 by the sum of the c_a.

## Replay and interpretation

`node research/physics-counterexamples/pauli-minimax-transition.mjs` checks both the finite equalizer identity and all 48 bin-gap polynomials, then replays 120 exact rational rate cases on both sides of the switch. The proof covers the continuum; the rate grid is a regression test. This extends QN-05's original low-rate minimax range, but does not claim the same sharp known-law risk interval throughout, nor address p>3/4. The p≈0.431 value concerns this finite ideal model, not a hardware error threshold or a fault-tolerance threshold. See QN-05 for the scope distinction from [Wagner et al.](https://arxiv.org/abs/2010.02243). No external referee, Lean, or priority claim.

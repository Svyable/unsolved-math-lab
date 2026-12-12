# QN-13: Exact transition in the fully calibrated five-qubit minimax risk

Keep the [[5,1,2]] code, ideal syndrome round, stochastic Pauli laws, proper marginals and full syndrome calibration of [QN-12](QN-12-FIFTH-ORDER-RESIDUAL.md). Let p denote the iid depolarizing rate, x=p/3, q=1−p, and t=q/x for p>0. Let R_Q be the optimal iid infidelity, with the same polynomial as QN-12. The exact minimax excess is

    R_minimax − R_Q = 512 x^5,          t ≥ 13 (0 < p ≤ 3/16);
                  = (304 + 16t) x^5,  10 ≤ t ≤ 13 (3/16 ≤ p ≤ 3/13).

At p=0 the excess is zero. This extends the prior plateau, proves its first breakpoint is exactly p=3/16 in this range, and gives the adjoining branch. In each region a compatible law attains the bound even for a decoder told its law. No claims are made for p>3/13 or a nonideal, multiround or hardware model.

## Plateau

In the QN-12 cochain coordinates u_a, give the eleven full words with indices 7,13,15,23,30,53,84,107,114,124,129 weight 16; all other u_a are zero. As before, indices are base three, least significant site first, alphabet X,Z,Y. The exact replay verifies the six syndrome equations, nonnegative atoms at t=13 (then throughout t≥13 by monotonicity), and iid/witness Bayes comparisons by the shift t=13+s with nonnegative coefficients. The nominal decoder's upper certificate c_a≤m(a) from QN-12 still applies and this law attains it.

## Transition: dual

Label the full stabilizer equations g_0,…,g_5 as in QN-12 and let G_i(a) indicate membership of cube a in equation i. Physical error indices are base four, least significant site first, alphabet I,X,Z,Y. Take the eight physical atoms J={106,123,174,191,585,600,653,668}, each with exactly one identity site. Let W(a) count the atoms in J that match cube a on every nonidentity site. Each such atom's nonnegativity says that the sum of u over its three matching cubes is at most t+3. The replay checks, at every cube,
    
    c_a ≤ 2 W(a) + G_0(a)+G_1(a)−G_2(a)−G_3(a)−G_4(a)−G_5(a).

Each G_i equation sums to 32. Thus Σ c_a u_a ≤ 16(t+3)−64 = 16t−16. Using Σ c_a = −320 gives the stated excess upper bound for the decoder uniform over the nominal preferred classes. The decoder is iid optimal throughout the interval by the exact checks below.

## Transition: matching law and verification

Put v=t−10. The affine law has u=10+2v on indices {6,30,43,114}, u=13+v on {53,84,94,104}, u=6−2v on {4,5}, u=3−v on {33,34,42,116,124,132}, and zero elsewhere. It has nonnegative full weights for 0≤v≤3, satisfies all six syndrome equations identically, and has objective 464+16v. For each physical atom and each nominal and actual Bayes comparison, form its polynomial P(v) and check nonnegative coefficients in (1+z)^5 P(3z/(1+z)). This proves every inequality for v∈[0,3), with equality endpoints handled by continuity. All calculations in the replay are integer; a numerical LP was used to find the candidate, not as proof.

Run `node research/physics-counterexamples/five-qubit-plateau.mjs` and `node research/physics-counterexamples/five-qubit-transition.mjs`. Each rebuilds the stabilizer and syndrome/logical tables. The proof uses the CPTP-to-logical-Pauli reduction already documented in QN-11. No independent referee, Lean, publication or novelty claim.

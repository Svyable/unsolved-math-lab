# QN-14: A second exact switch in the fully calibrated five-qubit minimax risk

Same [[5,1,2]] stabilizer code, ideal syndrome round, stochastic Pauli noise, iid depolarizing reference, all proper marginals and full syndrome calibration as [QN-13](QN-13-EXACT-TRANSITION.md). Let (p>0), (x=p/3), (t=(1-p)/x), and use the same Bayes-optimal iid reference risk (R_Q). Put

    Q(t) = t^4 - 4t^3 + 2t^2 - 12t - 179,
    α = the unique zero of Q in (5,6), approximately 5.273107.

Then the exact minimax excess on (0<p\le 3/8) is (x^5) times

| Ratio t | Excess divided by x^5 |
| --- | ---: |
| 13 ≤ t | 512 |
| α ≤ t ≤ 13 | 304 + 16t |
| 5 ≤ t ≤ α | t^4 − 4t^3 + 2t² + 4t + 125 |

The first branch is QN-13. The second switch is at (p=3/(3+α)), about 36.3% in this ideal finite model. The left derivative with respect to (t) at (α) is (16+Q'(α)), the right derivative is (16), and the excess is continuous. This is a decoder switch in the stated calibration model, **not a hardware or fault-tolerance threshold**. No claim for (p>3/8).

## Proof certificates

Use the cochain (u) of QN-12/13, with cube indices in base three (alphabet X,Z,Y, least significant site first). The same eight one-identity atoms and six histogram equations in QN-13 give the affine **upper bound** throughout (5\le t\le13), since the nominal decoder remains iid optimal there.

For (5\le t\le6) use one simple law: (u=t+3) on the twelve indices `3,7,13,23,32,33,43,53,86,93,116,123`, (u=23-3t) on `15,48,135`, and zero elsewhere. It satisfies calibration and its Bayes decoder switches at (α). Above (α) the nominal decoder is Bayes for this law and attains (304+16t). Below (α), the following lists give the equally weighted chosen logical classes for syndromes 0 through 15:

    [0], [0], [3], [0], [2], [2], [3], [3],
    [0], [0], [3], [0], [3], [3], [0,2], [1,3].

For the latter decoder every cube contributes a nonnegative coefficient to *success* as a function of (u). The positive coefficients have disjoint support from this witness and sum to (128) (after dividing the integer checker coefficients by four). Thus on **every** compatible law the decoder’s excess risk is at most its iid excess plus (128x^5), and this witness attains that bound. The iid difference divided by (x^5) is (t^4-4t^3+2t^2+4t-3). Since the decoder is also Bayes for the witness, even telling a recovery its law cannot improve the worst case. At (α) both bound expressions agree, including ties.

On ([6,13]) interpolate the endpoint cochains in `five-qubit-third-branch.mjs`. This auxiliary law has exactly the affine objective and the nominal decoder is Bayes for it throughout. It need not match the law from the smaller interval at (t=6); the optimal values agree.

## Exact replay

Run `node research/physics-counterexamples/five-qubit-third-branch.mjs`. The replay rebuilds the syndrome and logical tables from the generators, checks all 1,024 atom inequalities, all 243 cube dual inequalities for each decoder, the six syndrome equations, and all relevant iid/witness Bayes comparisons. It applies the integer coefficient test obtained by substituting (t=(a+bz)/(1+z)) and multiplying by ((1+z)^5). Only two Bayes comparison checks reduce to explicit multiples of (Q) whose sign depends on the side of (α); all other checks use coefficient nonnegativity on the full rational interval. The unique root and nonzero derivative follow from the endpoint signs and the exact shifted derivative. Numerical LPs found candidates; they are not needed to verify the proof.

The reduction from arbitrary syndrome-conditioned CPTP recovery to logical Pauli decisions is the one in [QN-11](QN-11-GENERAL-LEADING-CALIBRATION.md); the result is within that ideal setting and allows unrestricted stochastic Pauli correlations consistent with the stated calibration. No external referee, Lean, priority or publication claim.

**Next gap:** below (t=5), the three small-cochain nonnegativity certificates above no longer suffice. The decoder still gives a valid upper bound by its cube signs; what is missing is a compatible least-favorable law making it Bayes and saturating its bound, or evidence of the next decoder switch.

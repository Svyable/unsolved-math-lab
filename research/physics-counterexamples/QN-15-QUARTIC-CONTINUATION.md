# QN-15: Continue the exact quartic phase to p = 3/7

This extends [QN-14](QN-14-QUARTIC-SWITCH.md) in the same ideal five-qubit [[5,1,2]] stochastic Pauli model: all proper marginals and the entire syndrome distribution agree with the iid reference. Set x=p/3, t=(1-p)/x. For 4 ≤ t ≤ 5 (equivalently 3/8 ≤ p ≤ 3/7), the exact minimax excess above iid Bayes risk is
```
x^5 * (t^4 - 4t^3 + 2t^2 + 4t + 125).
```
Thus the decoder from the quartic phase remains optimal past the point where the previous particular least-favorable law ceases to be physical. This is not a hardware threshold or a claim for t < 4.

## A small interpolated least-favorable law

In the QN-12/14 base-three cochain coordinates, define a common set
```
3,7,13,15,23,32,33,43,48,53,86,93,116,123,135
```
At t=5, set u=8 on the common set and zero elsewhere. At t=4, use weight 7 on the common set and on 162,217,219, weight 4 on 56,63,166,176, weight 6 on 234, and zero elsewhere. Use the affine interpolation u(t)=(5−t)u(4)+(t−4)u(5). The two endpoint cochains are not mixed as physical noise laws: the baseline atoms also vary as t^j, so physical positivity must be checked on the entire interval.

The QN-14 decoder has nonnegative cube coefficients in its success probability; their sum is 128 in units of x^5 and their support is disjoint from both endpoint cochains. Thus it loses no more than 128x^5 relative to its own iid risk on any allowed law, and loses exactly that much on the interpolated law. Nominal Bayes optimality for the iid reference and Bayes optimality of the QN-14 decoder for the interpolated law are checked throughout the interval. The iid risk difference of the two decoders, in units of x^5, is t^4−4t^3+2t^2+4t−3; adding 128 gives the stated polynomial. The arbitrary-recovery reduction remains the one proved in [QN-11](QN-11-GENERAL-LEADING-CALIBRATION.md).

## Replay

Run `node research/physics-counterexamples/five-qubit-quartic-continuation.mjs`. It reconstructs the code from its generators and checks all six calibration identities, 243 decoder cube inequalities, 1,024 physical atom inequalities, and 200 Bayes comparisons. For every degree-at-most-five inequality p(t)≥0 on [4,5], it checks nonnegative coefficients of (1+z)^5 p((4+5z)/(1+z)), including the leading coefficient for the endpoint t=5. All arithmetic is integer; linear and integer optimization found the cochain but are not part of verification. No Lean, external verification, or priority claim.

For follow-up only: numerical feasibility for this same optimality witness shape holds at t=3.99, but fails at t=3.9 in the endpoint LP. Neither observation is an exact cutoff or an exact obstruction. Seek a new decoder or an exact separating dual below t=4.

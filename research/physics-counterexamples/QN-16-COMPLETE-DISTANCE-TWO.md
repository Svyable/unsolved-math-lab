# QN-16: exact minimax risk throughout the depolarizing range

This closes [QN-15](QN-15-QUARTIC-CONTINUATION.md) for the same **distance-two** [[5,1,2]] stabilizer code, one ideal syndrome round, stochastic Pauli noise, and all proper marginals plus the full syndrome histogram pinned to the iid depolarizing reference. The quantity is logical entanglement infidelity, allowing arbitrary syndrome-conditioned CPTP recovery as reduced in [QN-11](QN-11-GENERAL-LEADING-CALIBRATION.md).

For 0<p≤3/4 write x=p/3, t=(1−p)/x, and let R_Q(t) be the iid Bayes risk at that same p. The exact minimax risk is R_Q plus x⁵ times:

| Ratio t | Exact excess / x⁵ |
| --- | ---: |
| 13 ≤ t | 512 |
| α ≤ t ≤ 13 | 304+16t |
| β ≤ t ≤ α | t⁴−4t³+2t²+4t+125 |
| 3 ≤ t ≤ β | 2t⁴−6t³+2t²+6t−4 |
| 1 ≤ t ≤ 3 | (t−1)³(t+1) |

Here α≈5.273107807 is the root from [QN-14](QN-14-QUARTIC-SWITCH.md), and β≈3.955934486 is the unique root on (79/20,99/25) of F(t)=t⁴−2t³+2t−129. Equivalently (β−1)³(β+1)=128, and its rate is p≈0.431286408. The risk is zero at p=0. The last breakpoint t=3 (p=1/2) changes the iid comparison decoder, not the minimax decoder. The number 128 also appears for the **different distance-three perfect code** in [QN-06](QN-06-MINIMAX-TRANSITION.md); those two minimax risk curves are not interchangeable.

## Completing the old decoder's optimal interval

Use the base-three cochains of QN-15. In these coordinates the baseline is u_i=1 and a physical full-support atom has u_i≥0 after dividing probabilities by x⁵. An explicit 28-entry affine cochain U(t), given in the checker as (constant+slope·t)/6, is physical and calibrated on [79/20,4]. The old quartic-phase decoder has nonnegative success coefficients with sum 128 and vanishing on the support of U. Hence U minimizes its success. Every Bayes comparison for that decoder holds throughout [79/20,4] except one, which is F(t) after scaling back from the checker. Positivity and strict monotonicity F′(t)=2(t−1)²(2t+1)>0 for t>1 give the exact lower endpoint β. Combining with QN-15 proves that the original decoder stays optimal down to β.

As an independent obstruction, on the face that minimizes the old decoder's success, the sum of the class 0 minus class 1 mass gaps for syndromes 8 and 9 is exactly F(t) in units of x⁵. Those two gaps would both have to be nonnegative at a saddle point; their sum forbids that below β. The checker verifies the sum coefficient vanishes on all its 187 permitted cube coordinates. The full solution below is stronger than this separation.

## An equalizer for the entire remaining range

Use the deterministic logical-class decoder for syndromes 0 through 15:
```
0,0,0,0,2,2,1,2,1,1,0,0,3,3,1,2.
```
Every tensor-cube change has exactly zero effect on its success. Consequently its success is the same for **every** jointly correlated admissible law, not merely the exhibited witnesses.

Set g(t)=(t−1)³(t+1) and use the cochain
```
u(t)=1+(g(t)/128)·(U(t)−1).
```
This is a cochain blend, not an interpolation of noise laws at fixed rates. Both cochains satisfy the six syndrome equations identically; the verifier independently checks that all physical atoms and all cubes are nonnegative at the required rates. The only atom or cube polynomials not certified by a rational interval test are explicit positive multiples of −F(t) or −tF(t), so the mathematical domain is exactly [1,β]. The equalizing decoder is Bayes for this law, by all 64 bin comparisons. This proves sharp minimax risk for the entire remaining domain. The iid Bayes bin at syndrome 9 changes at t=3; comparison against its two branches gives the last two table rows. At β the adjoining formulas agree because their difference is F(β).

## Replay and limits

Run `node research/physics-counterexamples/five-qubit-complete-distance-two.mjs`. The standalone checker regenerates the code, checks both cochains against the 1,024 atom inequalities and 243 cube coordinates, all six syndrome equations, both decoder identities, and all Bayes comparisons. All polynomial tests use exact integer arithmetic with the same rational interval transform as QN-15 or the explicit sign of F. Linear optimization was used to discover the certificate, not to verify it. This is a finite mathematical model, not an experimental, hardware or fault-tolerance threshold. No Lean or external referee review, and no priority claim.

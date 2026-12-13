# Length seven: an exact correction and the remaining curves

## Scope

This change connects the period-60 table to the actual block LCM for every natural start. It formalizes elementary mathematics already described in this repository and in the correction-factor literature. Neither the periodicity nor the 22-ratio enumeration is claimed as a new mathematical result. The exact-head workflow determines the compilation and axiom status.

Write P_k(n) = product(n+1,...,n+k), L_k(n) = lcm(n+1,...,n+k), and D_k(n) = P_k(n)/L_k(n). The new Lean correction starts as a product of the successive gcd insertion factors. The proof establishes P_k = L_k D_k, positivity and the quotient identity. Gcd/lcm distributivity is proved from core gcd arithmetic, with no imported number-theoretic theorem or extra axiom.

Every pairwise gcd in a seven-term block depends only on a difference from 1 through 6. Those differences divide 60. Transporting this fact through the LCM insertion factors proves, for every n:

- D_7(n) = D_7(n mod 60).
- D_7(n+60) = D_7(n).
- The actual D_7 values belong to {12,24,36,48,60,72,120,144,180,240,360,720}.
- An equal-LCM pair with n<m must have D_7(n)<D_7(m).
- If n mod 60 is 23,29,53 or 59, no later start m>n has the same LCM.
- Equal residues mod 60 cannot collide at distinct starts.

The correction comparison excludes 1,995 of the 3,600 ordered residue pairs, uniformly over all starts. This is an infinite-family exclusion, but it precedes the familiar 22 Diophantine tails; it does not eliminate one of those complete tails.

## Exact remaining wall

The named reduction preserves the real arithmetic correction ratio. For every putative collision with n<m it produces a pair (a,b) from

(5,6), (4,5), (3,4), (2,3), (3,5), (1,2), (5,12), (2,5),
(1,3), (3,10), (4,15), (1,4), (1,5), (1,6), (3,20), (2,15),
(1,10), (1,12), (1,15), (1,20), (1,30), (1,60),

with (a,b) = (D_7(n)/g, D_7(m)/g), g=gcd(D_7(n),D_7(m)), and

    a P_7(m) = b P_7(n).

The disjoint target still requires excluding every such equation with m>=n+7 and its actual residue compatibility. No bounded search, outside curve computation, or small-length proof is promoted into that conclusion here.

## Fresh source correction

The previous prior-art audit said that a 14/5 threshold had not been located. A source is now pinned: [Julsgaard's length-seven handoff](https://github.com/T-Julsgaard/Erdos677/blob/a81ae3e2cba9c05200dad6be2e576f235a57fd03/src/research/handoffs/HANDOFF-LENGTH-SEVEN.txt). It reports an obstruction for its rational-function approximation approach and identifies an effective irrationality exponent below 14/5 for (b/a)^(2/7) as a sufficient next input. This is a documented outside claim, not a theorem certified by the present Lean audit. The handoff still leaves all 22 length-seven tails open. The underlying manuscript is [aiXiv:2612.03214](https://aixiv.online/abs/2612.03214), not the unrelated arXiv record with the same number.

Source code here was independently derived; no external verifier was copied. The generic correction normalization and finite-ratio framework are prior art, as already recorded in prior-art.md. No license is assigned to outside material by this change.

## Reproduction and controls

The workflow checks the pull-request head itself, uses Lean 4.36.0, treats warnings as errors, and checks 17 named transitive axiom reports against propext, Classical.choice and Quot.sound. It rejects proof placeholders and non-kernel decision shortcuts.

With Lean 4.36.0 on PATH, from this directory:

    export LEAN_PATH="$PWD"
    lean -DwarningAsError=true -o BlockLcm.olean BlockLcm.lean
    lean -DwarningAsError=true -o GcdDistributivity.olean GcdDistributivity.lean
    lean -DwarningAsError=true -o SevenPeriod.olean SevenPeriod.lean
    python3 check_seven_period.py
    python3 -O check_seven_period.py

Controls compare direct LCM division, gcd insertion and prime-power occupancy for every residue at five separated heights. They include n=0, period crossings, k=1, a false period-seven claim, the overlapping equality at starts 27 and 28, and different-length equalities 210 and 420. The last two are not counterexamples to equal-length disjointness.

No merge, external submission or registry action is authorized by this draft.

# Global triangular missing-difference gap: finite adapter

Scope: finite supporting theorem for Erdős #30, not a new coefficient or solved conjecture. Builds on the merged all-modulus proof in #70 and the written analysis in #68. The source definition of missing differences is unchanged.

For a list A of integer marks, let W_M be the sum of M-d over genuinely absent positive differences d<=M. Let xs be a duplicate-free list of positive missing multiple indices, q>0, m=length(xs), S=sum of their squares. For integer scale proxies K and s (eventually intended as floor(sqrt(N)) and floor(N^(1/4))), the exact hypotheses are:

    H>0, 49K <= 100m, 49N² <= 100H²K,
    1200 q³ S <= 103 N², 2H <= M, 2M <= 3sK.

Then the finite conclusion is

    3K <= 10 r_H,
    M² <= 10 s W_M.

Here r_H counts globally absent positive differences <=H, not strict ownership holes. For M>0 the latter inequality says the normalized triangular defect s W_M/M² is at least 1/10. No real casts, floors or divisions are hidden in the Lean statement. In particular the half cutoff may be rounded down. The integer inequalities leave strict margins at H~M/2, M~sqrt(2)N^(3/4), K~sqrt(N), s~N^(1/4), m~sqrt(N)/2.

Proof: inject the low missing multiples into genuine holes using #70. The resulting budget H²m <= q²S+H²r_H, plus q>=1, gives 588 q²S <= 103 H²K from the scale and moment hypotheses. Combining the size bound gives 10r_H>=3K after canceling H²>0. Every low hole contributes at least M-H to W_M. Thus 2W_M>=M r_H, and 2M<=3sK<=10sr_H implies M²<=10sW_M.

Acceptance: isolated pinned Lean 4.33.1 build of both modules, standard-only transitive axiom audit for all twelve named declarations, and exact-head repository CI. This note is a finite implication, not a claim that the moment hypothesis holds. The asymptotic instantiation of the scale margins and existence of a small-moment modulus (or alternative D-gap), the inverse completeness step, and the final uniform theorem remain open. No Palomar or solved-status change.

Replay from research/sidon-three-defect:
    export LEAN_PATH=.
    elan run leanprover/lean4:v4.33.1 lean -DwarningAsError=true -o AllModulusMoment.olean AllModulusMoment.lean
    elan run leanprover/lean4:v4.33.1 lean -DwarningAsError=true GlobalTriangleGap.lean

# Uniform square capacity for four consecutive blocks

**Lean candidate; exact-head certification pending.** This follow-up consolidates #133 into #114's existing full interval proof. It replaces the nineteen separate subset-size cases with one uniform inequality and the single endpoint case \(s=18\). There is no second definition of the scaled matching number or duplicate Hall transport.

## The unconditional scalar statement

For all natural \(s,a,b,c,d\),
\[
s\le ab,\qquad s-1\le cd
\quad\Longrightarrow\quad
16s\le(a+b+c+d)^2+12.
\]
The new declaration is `Erdos650.WeightedMulticut.four_capacity_square`. It has no upper bound on \(s\).

Put \(u=a+b\) and \(v=c+d\). The two product inequalities imply \(u^2\ge4s\) and \(v^2\ge4(s-1)\). If \(u\le v\), then \(uv\ge u^2\ge4(s-1)\). If \(v\le u\), then \(uv\ge v^2\ge4(s-1)\). Adding the three bounds gives \((u+v)^2\ge16s-12\).

For \(s\le17\), a Hall deficiency would give \(g=a+b+c+d<s\), hence \(g\le16\). Then \(g^2\le16g\le16s-16\), contradicting the square bound. At \(s=18\), the original integer-rounded AM–GM lemma gives \(a+b\ge9\) and \(c+d\ge9\). This recovers the unchanged `four_capacity` interface.

## Exact interval connection

The rest of `FourHall.lean` is unchanged from #114 at `f861fd1bd1af605a7ce67c61d7bac55b4200a381`. For every Hall subset, consecutive multiples across the first and third cuts give the required two products, with at most the input \(N\) lost at the final strict endpoint. Hall supplies a matching and the integer floor window embeds into the open real window.

Thus the changed capacity proof is used by the same full declarations `full_matching_four`, `fScale_four_of_le_eighteen` and `fScale_four_eighteen`. Their hypotheses still quantify every natural \(N\), every finite input set in \(\{1,\ldots,N\}\), and every real \(x\ge1\). The \(3N\) theorem through twelve is separately certified in #130; its proof status is not transferred here.

## Boundaries and evidence

The profile \((4,5,4,5)\) at \(s=19\) remains compatible with the adjacent cut products and has only eighteen marks. This is a relaxed occupancy obstruction, not a divisibility counterexample. The square bound is a reduction for larger \(s\), not a full resolution of the scaled problem.

At the initial consolidation, the local executor was offline and the new exact-head kernel audit had not run. Earlier #133's separate transport was removed after a concurrent full transport arrived in #114. The original duplicate is retained only in Git history, not as a second active proof file.

The current committed checker passed locally in both ordinary Python and Python -O: 390,625 unrestricted-size square controls, 130,321 eighteen-threshold occupancy profiles, 10,990 actual interval/matching controls, and 1,026 exact rational floor inclusions. Independent JavaScript replay also passed the square suite, with counts in \(0,\ldots,24\) and maximal permitted \(s=\min(ab,cd+1)\), including sizes above eighteen. CI reruns the complete script in both Python modes.

`verify_capacity.py` compiles two fresh copies and checks nine exact declaration names against the standard axiom allowlist. The dedicated workflow pins Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and checks the actual PR head. The existing #114 workflow also includes the new axiom report. The branch preserves #114's concurrent nineteen-point continuation and its source-specific receipts at `a68810d6e9feda7710c850cc55c8c0263776cd04`. Those receipts concern the original scalar proof; they do not certify this replacement. The dedicated nine-name audit and the complete twenty-six-name downstream audit must run on this head.

This is a smaller formal certificate for the same mathematical mechanism, not a claim of a new exact matching value. AI-assisted. No merge, upstream submission, or registry action.

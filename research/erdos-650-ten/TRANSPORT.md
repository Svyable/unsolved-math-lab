# Full Hall transport for the open 3N ten-divisor variant

**Status: complete source candidate, awaiting exact-head Lean audit.**
The earlier finite core's proof status is not transferred to this file.

## Exact statement

For every natural N, every finite A of positive integers bounded by N with
at most ten elements, and every real x >= 1, there is an injective choice
of distinct multiples in the open interval (x, x + 3N).
The public declaration is Erdos650Ten.matching_of_card_le_ten.
The resulting exact values are fScale 3 m = m for all m <= 10, hence
fScale 3 10 = 10. The empty-set N=0 case is included.

HasMatching and fScale copy the definitions of Erdos650Nine.lean at
4911121, with the namespace changed to Erdos650Ten to avoid duplicate
declarations when the earlier standalone file is imported elsewhere.
No original 2N source port is imported.

## Bridge crossed by the new source

The actual first-cut injection maps each divisor to consecutive multiples
in L x M. The second cut loses at most the endpoint divisor N.
TenCore.unique_deficiency leaves only (|L|,|M|,|R|)=(2,5,2), so the
first-cut injection is onto. Every pair therefore supplies an actual
divisor and closure under all its multiples.

The smaller of the two left points makes every middle point strictly
less than the second cut. Thus the successor multiple is strictly inside
the open right edge. Sorted middle points double backwards from the
first right point. The third multiple of the smallest gap lies between
two consecutive middle points, contradicting complete neighborhood
closure. This discharges every premise of TenCore.saturated_impossible.
Hall gives the integer matching; flooring x gives the real open-window
matching. The upper bound uses injectivity into the original finite A.

## Replay and evidence

Pinned Lean 4.33.1 and Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.
The dedicated workflow checks the exact PR head, rebuilds TenCore and
TenHall from source, audits all ten named transitive axiom reports, rejects
proof escapes, and runs both checkers with ordinary Python and Python -O.
No build pass is asserted until that exact workflow completes.

check_hall.py covers 57,348 exact cut/Hall instances, 180 integer and
fractional real-window matchings, the strict right endpoint, the
intermediate-multiple falsifier, and an independent CRT falsifier to
replacing 3N by 2N. At N=113 and x=53,241,485,121, the six strides
99,101,105,107,111,113 have only five neighbors in the open 2N interval.
Adding strides 1,2,3,4 makes a ten-stride counterexample to full matching
at 2N; the 3N matching is explicitly checked.

## Status boundaries

This is an unconditional finite-cardinality 3N variant once audited.
It does not settle arbitrary m or establish mathematical priority.
The source incorporates the written proof from PR #102/#109 and the
two-cut scaffold from PR #99; it does not inherit their certification.
The general interior-cut lemma in PR #111 is compatible with the cut
specializations used here, but its CI status is not used as evidence.
No registry submission, upstream PR, or merge is authorized here.
AI-assisted.

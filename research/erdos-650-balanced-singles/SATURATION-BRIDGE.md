# Saturation transport for the balanced thirteen-stride profile

This stacks on #149, 2b2db598e7d6d595b18df6e5c40be3332920228f.
The existing #130 exact integer proof supplies the crossing pairs and
single/multiple partition. The #149 additive core requires forbidden
outer differences and reflection completion. This file connects these
two layers for the balanced profile, with no assumed surjectivity or
reflection completion.

* The row index is the actual integer stride; the two crossing maps
  recover it by subtraction.
* With 13 rows and 10 singles, the low/high row sets have union S and
  intersection S minus singles, hence their cards add to 16. Both
  rectangles have 8 cells, so both crossing maps are onto.
* Onto implies forbidden outer gaps by taking actual preimages of two
  cells. Three named multiple rows exhaust S minus singles.
* Each preimage at the other lower mark is a single (which reflects
  into the right marks) or is the one exceptional multiple row.
  Likewise on the right. This derives both completion hypotheses of
  the order-free three_corners theorem.

## Follow-up: remove the explicit corner and closure witnesses

The three-cell theorem takes the complement of the occupied cells in the
2-by-2 grid. Its cardinality is exactly one; the missing cell fixes the
labels, and the other three have actual preimages. Thus principal_of_two_hits
needs only the consecutive middle-step relation for every multiple-hit row.

actual_three_hit_impossible uses the exact divisibility union membership iff
to obtain the extra two outside marks and all three middle marks. The
existing saturation theorem supplies the forbidden gaps. It retains the
actual integer start and strict right endpoint.

Remaining: Nat-to-Int conversion of HalfCut's actual neighborhood and
consecutive-pair data, sorted extraction of the two half-mark pairs,
and proving the multiple middle gap is a positive integer multiple of
its stride before invoking the three-hit exclusion. Other scalar profiles
remain. #144 also has written saturation arguments; this is an adapter
to #149, not a historical priority claim. Candidate until exact-head Lean 4.33.1
with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 compiles and
all thirteen named axiom reports pass. The parent's core must also compile; no
proof status transfers.

Independent Python diagnostic replay: 403 actual three-middle-hit cases and
1,764 missing-cell controls. At N=10,k=72,A={5,6,7}, there are four marks per
third and exactly three occupied middle-grid corners, but only three rows;
the crossing grids are not saturated and the left gap 6-5 equals 13-12.
This falsifies removal of the saturation/count requirement, not the target.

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

Exact remaining transport: convert the Nat crossing objects from
HalfCut.lean into Geometry (including the disjoint middle split),
exclude three-or-more middle hits using actual progression closure,
and extract/relabel the three occupied middle cells. This module
takes three explicit two-hit corner witnesses; it does not assume
the conclusion of the full matching theorem and does not claim the
whole principal profile is kernel-certified. Other profiles remain.

The #144 split-energy branch also contains a written saturation proof;
this is an independently formulated adapter to #149's theorem.
No historical novelty claim. Candidate until exact-head Lean 4.33.1
with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 compiles and
all ten named axioms pass. The parent's core must also compile; no
proof status transfers.

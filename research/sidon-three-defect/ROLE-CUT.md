# Localized role-cut theorem (Joint 2)

Base: bbb6a00a23a6312c597a1c69b01053708f92ce5c, branch research/sidon-three-defect-stability.
This is a finite, unconditional sub-obstruction theorem, not a uniform D-gap or an improved bound on Erdős 30. No priority claim.

## Exact carrier and hypothesis ledger

Let A be an integer Sidon set in the sum-unique sense (repeated summands allowed), and x not in A. A valid ordinary conflict is x+a=b+c with a,b,c in A and b<=c. Necessarily a differs from b and c. The case b=c is retained. A deletion list hits a conflict if it contains a member of its support. For any finite distinct list C of valid conflicts, let P be its actual parents a and S its actual summands b,c.

**Theorem.** Every hitting list has length at least |C| iff P and S are disjoint. Parent deletion realizes the upper bound |C|; lists may contain duplicates, which cannot improve the minimum.

Proof: Sidon makes a parent unique to its conflict and a summand unique to its conflict, including midpoint conflicts. Distinct conflicts can therefore overlap only across roles. If the role sets are disjoint, supports are pairwise disjoint: an induction erasing a paid deletion point gives the lower bound. Conversely if a parent of one conflict occurs as a summand of another, those conflicts are distinct; delete all parents except the second, and the first pays both. This yields a cover of length |C|-1.

**Repair adapter.** For any deletion list D, (A minus D) union {x} is Sidon iff D hits every valid ordinary conflict and every reflected pair u+v=2x. There is at most one unordered reflected pair. Proof sorts the two summands of each ordinary relation and exhausts how many copies of x occur on either side of a collision. This includes x on both sides and repeated summands. In particular every genuine repair pays the localized role-cut lower bound, even when other conflicts are present.

**Foreign structure:** graph overlap/matching, with the actual integer conflict arithmetic re-proved. Only the role-disjoint case is assembled in Lean; the full matching number identity is independently replayed computationally, not promoted as a Lean theorem. A mutual cross-role overlap implies a reflected pair, but excluding reflected pairs does NOT force the graph to be a forest/bipartite. Witness A={0,2,3,7}, x=4, ordinary conflicts (0,2,2),(2,3,3),(3,0,7); no pair sums to 8. A second distinct-summand witness: A={-13,4,9,100,104,113}, x=0.

The source hypotheses that cross: genuine sum uniqueness, exact integer equations, nonduplicated conflict collection, and x not in A. No asymptotic profile, stability, hole location, or D-gap has crossed. The next required lemma is that the actual forced Joint 2 holes have role-separated conflict subcollections of sufficient normalized total mass; the finite lower bound cannot supply this distributional hypothesis by itself.

## Reproduction

From repository root:

    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true research/sidon-three-defect/RoleCut.lean
    python3 research/sidon-three-defect/role_cut_replay.py
    python3 -O research/sidon-three-defect/role_cut_replay.py

The Lean module is standalone (Lean core, no Mathlib) and prints the axioms of every exported theorem. The checker enumerates actual integer Sidon sets, all deletion subsets, all local conflict subsets, and exact overlap matchings. Its controls include separated midpoint conflicts, a no-reflection triangle, a distinct-summand triangle, a two-way overlap, and the reflection-only boundary. No solver or statistical sampling is used.

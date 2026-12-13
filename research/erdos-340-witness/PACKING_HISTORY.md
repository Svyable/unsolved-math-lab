# Packing duality and exact greedy-history recurrence

Two independent bridges extend the certified Sidon repair package. No asymptotic growth claim or mathematical-priority claim.

## Apex 1 (unconditional): packing duality
For finite Sidon A and x above all of A, the minimum number of old elements whose deletion allows x is exactly the maximum number of pairwise disjoint normalized witnesses x+a=b+c, b<=c. An optimal deletion list consists only of the lower endpoints of a maximum packing. The proof is not an invocation of Koenig's theorem: choose the witness v with largest lower endpoint, delete v.a, remove all witnesses hit by it, and recurse. Every witness overlapping v is hit by v.a (by previous endpoint ownership and rank). Thus recursive choices form a disjoint packing; their lower endpoints hit every witness. Weak duality is proved directly for every cover, including lists with repetitions. This identifies a concrete certificate on both sides of the optimum and eliminates the need to solve matching as a separate optimization problem.

Apex: Sidon340.PackingDual.exact_packing_duality. The witness list is constructed internally, and the maximum and minimum are attained. The deletion list has length |P| and consists of distinct old lower endpoints (distinctness follows from disjoint supports). No forest theorem for interior candidates is assumed. The interior counterexample A={1,3,8,17}, x=10 produces a triangle of obstruction supports {1,3,8}, {1,8,17}, {3,17}; the maximum packing is 1 while the repair cost is 2.

## Apex 2: actual history, not edited prefixes
For x above all of A and y>x, let F(A) be candidates with a normalized witness and Delta(B) the positive difference set. Then

    y in F(A union {x}) iff y in F(A) or y-x in Delta(A union {x}).

Proof: in a normalized witness for y, the largest summand either precedes x, in which case all elements precede x, or equals x. The latter gives y-x=b-a. Conversely either clause constructs a witness. If x is accepted, this is the exact next-admission mask (complement of the two obstructions). Consequently, if a greedy gap exceeds d>0 and d is absent from the enlarged prefix's positive difference set, the rejection of x+d predates x. The history theorem is a reduction, not a proof of a uniform bound on gaps.

Apex: Sidon340.History.greedy_shadow, next_admissible_iff, rejection_update. The exact remaining problem is to bound the runs of the union of the carryover mask and the difference mask along genuine greedy prefixes. No use of deletion-based exchange to change the history.

## Replay
The inherited verification pipeline compiles and audits the new modules and independently checks packing/cover optimality, the history mask, and missing-difference shadows along a finite greedy prefix. Only observed exact-head CI certifies the new scope. Stacked on PR #172, which itself is stacked on #147. No registry submission.

## Sharper falsifier: no diagonal is necessary for an interior failure

A={0,2,3,7} is Sidon and x=4 is fresh. There is no old pair summing to 8. The normalized witnesses are (0,2,2), (2,3,3), (3,0,7), giving a triangle in the triple-only overlap graph. Maximum disjoint packing is 1; deletion cost is 2 (delete 0 and 2 to leave {3,4,7}). Hence removing the diagonal does not restore packing duality. PackingBoundary.lean encodes these controls for kernel verification; replay.py checks the exact deletion optimum independently.

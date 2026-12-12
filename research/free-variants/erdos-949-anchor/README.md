# Erdős 949: anchored-translation wall (free variant)

Status: written proof + exact computational controls; Lean candidate, pending kernel CI.
This is a free-variant falsifier, not a solution or disproof of the original problem.
Novelty not established. Palomar exact-term web search returned no matching indexed entry;
the dynamic registry was not exhaustively enumerated. No registry submission.

Original statement: [FC pinned 9c07ad104a66d835e6318480010d5c17f940adec](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/ErdosProblems/949.lean), blob ca59fa8d7fb1068a7bdf5d846971afa4e7c8acd2. The original is marked research open, while the Sidon variant is solved. [Literature/status audit](https://proofxiv.org/problems/erdos-problem-949-erdos-949) identifies the four-variable additive relation as an obstruction to transplanting the Sidon translation argument. [Measurable case](https://www.erdosproblemaday.com/report/949) is already known; no novelty claimed for our positive control. [Registry](https://palomar-registry.org/).

## Exact free variant and proof

For a nonempty sum-free S in R, does some a in S make A=S-a satisfy A disjoint from S and A+A disjoint from S? FALSE. For every real r with 0<r<=1/3 let S be the union of the open intervals of radius r centered at -3,-2,2,3.

Sum-freeness: for any three centers c,d,e, the integer c+d-e is nonzero, hence has magnitude >=1. Three perturbations each strictly smaller than r cannot cancel it because 3r<=1. The bound is sharp: if r>1/3 then 5/3 belongs to the band centered at 2 and 10/3 belongs to the band centered at 3. If r<=0 the bands are empty.

Every anchor a has a neighbor a+1 or a-1 in S, by the two paired bands. Both 2 and -2 belong to S. Consequently S-a contains 1 or -1, whose diagonal sum is in S. This is the reusable unit-neighbor wall. The translate itself is disjoint from S by sum-freeness. The general criterion for the second condition is the absence of u+v=z+2a with u,v,z in S.

The original conclusion holds here: the interval (-1/2,1/2) and its sumset (-1,1) avoid S. Both S and this witness contain nonempty real intervals and thus have cardinality continuum. The Lean core states the open-band containment and avoidance directly; the cardinality inference is written, not a kernel-checked cardinal statement.

## Controls and closure

Positive: {2,3} has anchor 3. Falsifier: {-3,-2,2,3}. Boundary: radius 0, 1/3, and immediately above 1/3. Perturbation: remove -3, anchor -2 succeeds; rational interior offsets retain the wall. Heuristic null: all nonempty sum-free subsets of [-n,n] minus {0}, n=1,2,3, with counts (3,0), (8,0), (29,1) of (eligible, failing all anchors). No asymptotic inference.

Reproduction: python3 controls.py; lake exe cache get; lake build; lake env lean Erdos949Anchor.lean. Acceptance gate is exact-head CI with exit 0, no proof holes and only propext, Classical.choice, Quot.sound. Local Lean unavailable; no certification claim until CI. Next flip: replace full translates by continuum-sized subtranslates, requiring a new combinatorial mechanism. The four-band construction does not obstruct this (small subintervals work).

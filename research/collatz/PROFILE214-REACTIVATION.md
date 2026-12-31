# Principia profile214: reactivation and rank-safe attack

Date: 2026-12-10. Status: source/specification verified by inspection; independent kernel audit pending. PP-0008 and Principia remain separate research tracks, with an explicit interface for transport.

## Pin

Upstream: [sync PR #8](https://github.com/PrincipiaMathOrg/collatz-low-clocks/pull/8), SHA 11eed2df36508618af4ec2a3df933af752e8d6d2, Lean v4.36.0, Mathlib v4.36.0.

- OneFamilyReduction.collatz_iff_profile214: (∀ n, 0<n → ReachesOne n) ↔ ∀ k, ReachesOne (10+144k) ↔ ReachesOne (89+1296k). This explicitly includes cycles and divergence. It is a reduction, not a solution.
- OneFamilyStepBridge.collatz_iff_stepOn_residual11: (∀ n, 0<n → ReachesOne n) ↔ OneFamilyResidual.StepOn Residual11.
- Residual11(B) := TriplingFullHorizonResidual.Residual4(B) ∧ ¬Class11(B). Residual4(B) := test4(B/144)=false, where test4 combines TriplingSymmetricResidual.test and fullPair (two bounded short-ancestor searches at the bit-length horizon).
- Class11(B) iff ∃t, B=10+144(12374+19683t) and S(gateA(t)) and S(gateB(t)), with gateA=10+144(10300+16384t), gateB=10+144(7725+12288t).
- S(B) iff an exact request ray reaches B with positive stride, B mod 144=10, and the source does not strictly descend within its bit-length shortcut budget. The check includes the final iterate. Source: TriplingOneFamilySparseRequests.sparse_iff and TriplingMersenneSupport.S. The table has 18,822 rays.

StepOn(R) requires every shortcut-invariant predicate P, positive B in S∩R, and comparison premises for every admissible c with V(c)<V(B); conclusion P(B)↔P(9B−1). The rank is V(c)=c on S and V(c)=1769481c outside S for admitted parents. At sparse B, the wallet also supplies labels P(x)↔P(1) when 0<x and 196609x≤B. Ordinary numerical size reduction alone does not pay arbitrary comparison debt.

## Concrete transfer to Svyable/collatz

[PR #4](https://github.com/Svyable/collatz/pull/4) contains independently generated uniform affine orbit meeting proof candidates, a replayable scanner and an independent pinned upstream audit workflow. The scanner found 13 disjoint adjacent rays (82/256 residue classes at depth 8) and two direct profile rays (3/4096 classes at depth 12). These counts are not sparse residual coverage and do not claim novelty relative to the full Principia corpus. The direct rays require no induction hypothesis. Example: T^15(178426+294912t)=T^15(1605833+2654208t)=11909+19683t.

Principia's adjacent normalization uses k=22+32j and smaller parent index k0=2+3j. For j=7+8t, the two adjacent numbers meet after three shortcut steps at 18920+19683t. But to transport the result through the upstream normalization, the comparison at c=298+432j must be established independently or S(c) must hold. The cheap non-sparse rank window fails identically: 1769481*c > B=3178+4608j. Thus do not close any residual row solely because c<B.

## Next bounded attack

1. Obtain kernel and transitive axiom reports for both pinned upstream theorems. Existing upstream PR CI may build only the LowClocks import closure. Our independent workflow explicitly builds both modules; failures from memory or missing dependencies are certification gaps, not mathematical refutations.
2. Decode/request or evaluate the exact sparse membership predicate for the adjacent rays. Rank-aware graph edges: physical orbit meeting (free), paid lower gate (strict V), or two wallet labels (both positive and within budget). Never treat a smaller orbit intersection as a paid sparse gate without checking its rank.
3. Prioritize proving an invariant that supplies the smaller parent comparison without S membership, or proves simultaneous membership on an infinite subfamily. For the direct profile rays, prove the intersection with Residual11 is nonempty before claiming genuine residual shrinkage.
4. Preserve the independently open PP-0008 F-iteration uniform termination problem from [PR #39](https://github.com/Svyable/unsolved-math-lab/pull/39); a successful profile comparison or finite F replay does not solve it. Compose only explicit certified meeting identities.

No universal Collatz proof, and no independent Lean build result yet. The new source supersedes the earlier access-based phase-1 rejection, not the truth-first certification standard.

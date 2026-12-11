# Finite missing-moment cutoff inequality

**Scope:** standalone finite supporting lemma for Erdős #30; no new upper-error coefficient or conjecture solution. Source and proof plan: [research PR #68](https://github.com/Svyable/unsolved-math-lab/pull/68), motivated by [Fang's AI-assisted preprint](https://hexagonmath.org/2612.01079v1). No external result is imported.

For a finite list of natural-number marks A, positive modulus q, integer cutoff H, and a duplicate-free list of positive missing-multiple indices h_i, put m = length of that list and r = number of genuinely missing positive differences at most H. Then

    H² max(0,m-r) ≤ q² sum_i h_i²
    q H² m ≤ q³ sum_i h_i² + q H² r.

Each low missing index maps injectively to a missing positive difference at most H. Each remaining index has q h_i > H and pays at least H² in the square sum. The result holds without a Sidon assumption. In particular it applies to the first floor(|A|/2) missing positive multiple indices once that list is instantiated.

The Lean file defines the actual Boolean difference predicate and filtered positive-hole list; it proves the injection rather than assuming a count bound. The seven named declarations are audited by the standalone CI workflow with Lean v4.33.1, warnings as errors, no sorry/admit and only standard foundational axioms. Replay:

    elan run leanprover/lean4:v4.33.1 lean -DwarningAsError=true research/sidon-three-defect/AllModulusMoment.lean

Acceptance gate: the exact PR head must pass the isolated Lean check, all seven transitive axiom audits, and repository-required checks. PR #68's broader conditional analyses and unproved inverse/rigidity claims are intentionally excluded. The earlier check at d4c8b36 failed on unused simp arguments, an unavailable tactic, and an implicit relation inference; this slice repairs those diagnostics without weakening the statements.

Remaining work: real normalization and rounding, first-missing-list instantiation in the larger proof, uniform small-moment existence (or another global D-gap), and inverse completeness. No Palomar submission or solved-status change.

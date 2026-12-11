# All-modulus moment: Lean verification ledger

Target: fixed uniform epsilon below 2sqrt(2)/3, not a solved Erdős #30 claim.

Source: AllModulusMoment.lean, added at e2dfe0ec1de74f8d191c42039909f503e0337dc6. CI definition: d4c8b36c80e72a74f1e0a804b7e97b1e1daf1c29. This is a research candidate, not yet kernel-certified.

## Exact scope

The finite statement uses integer cutoff H, positive modulus q, a list A of actual marks, and a duplicate-free list xs of positive indices with no pair of marks separated by q*x. For the first floor(k/2) missing multiple indices, instantiate xs with that list. No ordering assumption is needed for the inequality; minimality of the list is irrelevant to this finite step.

- cutoff_budget: weighted budget for any index list.
- moment_lower and cubic_budget: integer lower and reverse additive forms with an explicit low-count upper bound.
- lowCount_eq_filter: connects recursive count to a list filter.
- lowCount_le_globalHoles: proves low missing multiples inject into the actual positive hole list, rather than assuming this bridge.
- actual_moment_lower and actual_cubic_budget: specialize to the mark-list difference predicate. These are the exact division-free finite core of the preceding written note.

For a real cutoff use its floor H; a limit proof must account for rounding. The real normalization, first-missing-list instantiation, asymptotic uniformity and D-gap conversion remain to be formally connected. No proof that a small-moment modulus exists. No inverse completeness or sparse-matching exclusion proved.

## Replay and status

```sh
elan run leanprover/lean4:v4.33.1 lean -DwarningAsError=true research/sidon-three-defect/AllModulusMoment.lean
```

Local connected Mac has the pinned Lean 4.33.1 executable. A scratch invocation was started, but no diagnostics, exit status or axiom output were available at the checkpoint under concurrent machine load. No success or failure inferred. The isolated CI workflow checks all seven named transitive axiom reports against standard foundational axioms; no workflow run was returned when queried at d4c8b36. Independent completed replay is required. Candidate not eligible for merge as certified.

Next: obtain exact-source Lean exit 0; repair any diagnostics; then formalize normalization and quantitative D transfer, keeping the remaining mathematical obligations visible. No Palomar or external submission.

# Verification ledger — December 12, 2026

## Evidence rule

A theorem is locally checked only after the exact source returns Lean exit 0 with warnings treated as errors and its transitive axiom output is inspected. A complete source file, successful Python test, mathematical source review, or previously checked donor does not meet that rule for a new theorem.

The full finite result remains **candidate Lean source**. The asymptotic result remains **written only**. Novelty is **unestablished**.

## Sources with completed local module checks

The compiler was Lean 4.33.1, build 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Commands used -j1 and -DwarningAsError=true. Only propext, Classical.choice, and Quot.sound appeared across the named reports; some fixtures used no axioms.

| Module | Exact Git blob | Named reports |
| --- | --- | ---: |
| Window.lean | 458c50c0a1f7323b5d26b595e38fb9fcfb2ffaf2 | 13 |
| Concentration.lean | 3223ebb7bd0e7551836a1dcee4f899a5a5fdf1cf | 7 |
| Packing.lean | f75628c0f9081689ad6f673e81c8f92088f441e7 | 10 |
| Bands.lean | 45dd4c48895edec16f276e55fa2e72dd707066eb | 8 |
| CenterSequence.lean | 7390f18ba5e46e131495e12e6d2228270ef07831 | 3 |

These are 41 named reports across five modules. Their status applies to these source blobs and their checked dependencies. It does not establish full-branch CI success.

## Sources awaiting successful replay

| Module | Exact Git blob | Expected named reports |
| --- | --- | ---: |
| Critical.lean | d0a3920caa8f75e5df79d1ee8562a7e9140cd4d2 | 1 |
| WindowInjection.lean | 91634fd2ffd9715fd395ef94166f09789587fe20 | 7 |
| ChoiceEnumeration.lean | 019d835579679c88e27a078edd1ece4442c156bf | 6 |
| WindowFamily.lean | 8a62e6ce400dc100779bb97154472768e519a335 | 11 |
| WindowBand.lean | b8149c74d9d3ac9b95d7d1523dba445fef930ee8 | 5 |
| Budget.lean | f09233ba66308668975bc7a00f21fa7d7a4c874b | 5 |
| FiniteCount.lean | 509df57d085f3a36d51772e6824fd852a28b88ea | 1 |

These are 36 further reports, bringing the complete replay inventory to 77. No success is claimed for this group.

The later local attempts to load or compile Lean repeatedly timed out without diagnostics. An import-only probe also timed out before its first #check output, and a smaller import probe did not complete. This establishes a verification obstruction independent of substantial theorem search; it does not establish the underlying host or compiler cause. Missing .olean files then blocked dependent modules. No timeout has been treated as a proof result or as a theorem counterexample.

## Independent finite regressions

The regular checker at Git blob 298fdd149e29d9ca566d612b7d7c8b2fa5cf3a32 passed both normally and with Python -O, with identical output:

| Test family | Cases |
| --- | ---: |
| Actual arithmetic windows by independent exponent-pair enumeration | 2500 |
| Exact unit-step window identities | 2500 |
| Exact doubling identities | 2500 |
| Full residue bijections | 500 |
| Direct Boolean assignments checked | 251516 |
| Small actual-window band replays | 55 |
| Small actual replays selecting multiple bands | 0 |
| Exact moment and three-quarter controls | 1365 |
| Positive-half controls | 60 |
| Generic packing and union cases | 729 |
| Exhaustive oracle subsequences | 23328 |
| Generic cases selecting multiple bands | 475 |
| Hypothesis-dropping falsifiers | 7 |
| Marginal-count-preserving perturbation pair | 1 |

The zero in the small arithmetic multi-band row is intentional. It must never be reported as successful testing of multiple actual bands.

An additional exact event experiment at p=3,T=2^4096 found k=4098,q=65,2586 distinct jump events, and four selected actual centers. Each selected center was checked by reconstructing its arithmetic window. This independent JavaScript BigInt experiment is evidence about actual centers, motion, and packing only; no subset enumeration was attempted at that scale. Its fast-window algorithm also matched direct exponent-pair enumeration on all 2500 small windows.

The current Python checker is Git blob 21d17a935a9383593179e5c70381a260bc841554. It adds the sparse giant-center case and the fast-window comparisons. Its normal run reached a 45-second timeout without output during the execution-service disruption; a standalone true command also stalled. Normal and optimized execution of this expanded checker remain pending. Its Python syntax check did return exit 0. The prior verified Python checker is preserved at commit 8ef8768d5245b5d49c4362d2d1857639dc1ccd76. The independent BigInt replay is not substituted for a passing Python job.

## Exact remaining wall

1. Run the entire 12-module source sequence successfully, including critical_density_finite. Fix any actual elaboration or kernel diagnostics before promotion.
2. Require all 77 named transitive axiom reports and the independent tests at that same source SHA.
3. Formalize the square-root/logarithm scale choice and the transfer to every sufficiently large X before labelling the asymptotic statement Lean-verified.
4. Finish exact-statement prior-art checking before claiming a new theorem or submitting a registry entry.

The candidate finite declaration assumes only p>1, p odd, T>0, q>=1, and columnCount p T+1 <= q*q. Its output is an actual Nodup list with positive values, a common finite upper bound, concrete strict-ratio representation witnesses, and the count inequality. It does not assume a density theorem, a randomness heuristic, an unproved matching claim, or a probability-model correspondence.

## CI interpretation

replay.sh clears stale project object files and records SHA-256 hashes of the actual source bytes. The dedicated workflow checks out and verifies the push SHA or the PR source head SHA, not a synthetic merge commit.

The workflow compiles before running the complete axiom audit and the two checker modes. Logs are uploaded even after failure. Queued, cancelled, or timed-out jobs remain incomplete evidence. Read the current PR head's jobs; do not transfer status from another commit.

This is a draft research PR. No main-problem resolution, priority, merge, upstream contribution, Palomar submission, or bounty eligibility is claimed.

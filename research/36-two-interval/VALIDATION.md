# Verification ledger: exact source boundaries

Recorded 2026-12-12. The written two-interval proof is complete.
The full discrete Lean apex is **not yet certified** at this snapshot.

## Successful local compiler observations

| Module | Source blob actually compiled | Lean | Result | Named audits |
|---|---|---|---|---:|
| Overlap36.lean | a2b6aff64af84e0c33def5f44d7265f58ba5745a | 4.36.0 | exit 0, warnings treated as errors | 6 |
| Geometry.lean, earlier snapshot | e2272779dda24655e91f487289d6aaeb0b805c74 | 4.36.0 | exit 0, two unused-variable warnings | 8 |
| IntervalCounting.lean | aa7df123d67a7bf5753d3973dbdab7c80466a5bc | 4.36.0 | exit 0, no warnings, strict flag not supplied | 4 |

The corresponding raw audit text is preserved in validation/.
All reported dependencies belong to {propext, Classical.choice, Quot.sound}.
No admissions or custom axioms appeared in those outputs.

Geometry's current source blob a0621a917a25411ee1e748a3984c6e204ef1f962
only renames the two warned binders. Its strict rebuild is still pending;
the earlier source's status is not silently transferred.

DiscreteBridge.lean current source blob
5f19e38e783d1b250ed563fe04d6e95b03c05b91 contains the full finite-count
equivalence exact_two_interval_peak and the lower-witness theorem.
No successful compiler output for that module has been observed.

Thus there are 18 successfully compiled named declarations across the
recorded development snapshots, of which 10 have the same source blobs
in the current tree. The full workflow expects 27 named audits.
This is deliberately not an all-green certification.

## Independent regression

The committed check.py ran successfully:

    {"all_run_tuples_N_max": 18, "boundary_reflection_cardinality": true,
     "construction_N_max": 200, "run_tuples": 19285, "status": "PASS",
     "three_interval_falsifier": {"N": 12, "peak": 5, "two_interval_bound": 6}}

An independently written JavaScript pair counter also passed the same
19,285 profiles and constructions through N=200. The finite checks
validate encoding and falsifiers; they are not a universal proof.

## Infrastructure wall

The initial dedicated GitHub run 48984602402 and repaired-head run
48985727788 remained queued at the last observation in this turn.
Use the Actions run attached to the final commit for current status.

After the successful local module builds, the executor repeatedly
disconnected. Later even a minimal Lean "#check Nat" subprocess timed
out under both the 4.36.0 and 4.33.1 binaries. A bounded strict rebuild
of the same previously successful core also timed out without output.
Those timeouts provide no Lean theorem diagnostic and do not count as
successful builds. Python finite-count tests continued to run.

The pending gate is one complete strict compile at the committed head,
including DiscreteBridge, followed by the named axiom audit and both
semantic and negative tests. No Palomar submission or unrestricted
Erdős #36 resolution follows from the partial local observations.

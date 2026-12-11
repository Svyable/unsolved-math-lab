# Variable-cut capacity: exact overlap correction

Status: **written proof and exhaustive finite replay; Lean candidates not yet certified.**
Parent: bbb6a00a23a6312c597a1c69b01053708f92ce5c (three-defect stability).
Claimed scope: finite distance ownership and overlap correction, not the full
middle-fill obstruction. The original problem is
https://www.erdosproblems.com/30; formal specification is
Svyable/formal-conjectures, FormalConjectures/ErdosProblems/30.lean.

For any cut c of a perfect cyclic difference set D, let G_w be the graph of
non-wrapping original short arcs of length at most w, W_w the wrapped original
short arcs, R the deleted vertices, and S_w the set of short positive differences
of a Sidon completion involving at least one new mark. The unique original
short-arc owner of each distance in S_w either wraps or meets R: otherwise both
endpoints are retained and the distance collides. Hence S_w injects into
wrapped or freed distance labels. Counting endpoint incidences gives

    |S_w| + e(G_w[R]) <= |W_w| + sum_{x in R} deg_{G_w}(x).

Indeed the number of incident edges equals the sum of deleted endpoint
incidences minus the number of doubly deleted edges. This is at least as
strong as the previous local allowance |W_w| + |R| maxdeg(G_w). It holds at
each cut and scale separately, including empty R or G_w.

Lean candidates:
- CutCapacity.lean: generic finite owner-label image bound and exact overlap.
  The owner hypothesis is explicit; applying it to the cyclic geometry remains
  a separate bridge. The two endpoint-filter counts are the degree sum by
  double counting.
- CutCapacityCount.lean: standalone list-occurrence counting identity and
  conditional corrected capacity; does not prove the owner hypothesis.

Verification:
- python3 research/sidon-three-defect/cut-capacity-replay.py
  exit 0: checked=448826 strictly_sharper=438491 tight=35132.
  Fixtures are perfect difference sets of orders 7, 13, 21; all retained
  subsets, one/two new marks, all Sidon cuts, all positive short scales.
  Exact finite replay only.
- Local Lean 4.35.0-rc2 (11acb17ec6b07a8f9e9173e6845197929540936b),
  Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
  Direct commands: lean -DwarningAsError=true <file>, with matching
  LEAN_PATH for CutCapacity.lean. The initial attempted direct --wfail
  invocation was rejected (Lake flag, not Lean flag). Both subsequent Lean
  processes were stopped without results under severe swap pressure
  (22,678.81 MiB used). No successful build or axiom report to claim.
  Standalone counting replay is configured in a scoped CI workflow;
  finite-owner Mathlib replay remains outstanding.

Ranked remaining gaps:
1. Uniform multiscale demand: for each admissible critical configuration and
   each candidate cut, prove that some short scale forces new-distance demand
   beyond the exact capacity. No average-cut substitute. This is still open.
2. Establish the precise structural transfer from arbitrary near-extremal
   Sidon sets to the Singer-core representation, or find a different
   representation; no hypothesis transfer has been certified.
3. Lean-check the owner-label finite theorem and actual cyclic geometry,
   then compose with any eventual demand theorem. Formalize the lower-bound
   side of the original two-sided statement separately.

Even a successful critical-regime exclusion is not the full all-epsilon
conjecture. No new asymptotic bound or novelty claim; no Palomar submission.

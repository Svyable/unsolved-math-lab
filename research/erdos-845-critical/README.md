# Erdős 845: critical smooth-sum count

This branch develops a lower bound for the **strict critical ratio p**. The full finite argument is now expressed as candidate Lean source. Its complete replay is still pending. Five prerequisite modules returned local Lean 4.33.1 exit 0 with standard-only axiom reports; that evidence does not certify the seven remaining modules or the final theorem.

The geometric idea is to slide a narrow window over the smooth numbers. Each window supplies many distinct sums near its center. The center travels farther than the sums spread. Keeping well-separated centers turns those local supplies into a lower bound for different represented integers.

## Exact target

For odd integer p >= 3, let R_p(X) count positive integers n <= X expressible as a sum of distinct numbers 2^a p^b, a,b >= 0, with largest summand strictly less than p times the smallest.

For T >= 1, write k = ceil(log_2(pT)), K = k+1. The finite target is

    32 q R_p(2 p T K) >= T k       whenever q >= 1 and q*q >= K.

FiniteCount.lean states this through an actual list of different positive represented integers. It uses the constructive columnCount p T instead of a real logarithm. This is an explicit numeric square condition, with no conjectural analytic hypothesis.

The written consequence is R_p(X) >>_p X / sqrt(log X). Neither the complete finite theorem nor the asymptotic transfer currently has a successful full Lean replay. See [PROOF.md](PROOF.md) for the backwards proof and [VERIFICATION.md](VERIFICATION.md) for the exact certification boundary.

## Implemented bridge

| Module | Role | Current local evidence |
| --- | --- | --- |
| Window | Actual arithmetic windows, unique columns, doubling, movement and step bounds | Checked |
| Concentration | Exact finite second moment; positive concentrated half; energy and radius estimates | Checked |
| Packing | An actual greedy separated sublist and its count budget | Checked |
| Bands | Disjoint bands produce a duplicate-free union and add their counts | Checked |
| CenterSequence | Instantiates packing on the actual smooth-window centers | Checked |
| Budget | Combines the two finite count budgets with constant 32 | Replay pending |
| Critical | Abstract odd-coefficient binary residue injection | Replay pending |
| WindowInjection | Identifies that residue code with actual ordinary sums | Replay pending |
| ChoiceEnumeration | Boolean enumeration and concrete selected-summand witnesses | Replay pending |
| WindowFamily | Distinct actual sums, strict-ratio witnesses, finite-universe bound | Replay pending |
| WindowBand | Discharges concentration hypotheses for each actual window | Replay pending |
| FiniteCount | Assembles the final list and finite lower bound | Replay pending |

“Checked” means an actual local warning-as-error compiler run returned exit 0 for that source, with the named transitive axiom reports. It does not mean GitHub CI has run at the latest commit.

## Reproduce

Use the pinned toolchain leanprover/lean4:v4.33.1 and run:

    bash research/erdos-845-critical/replay.sh

The replay clears stale project objects, compiles modules in dependency order with warnings as errors, requires all 77 named axiom reports, allows only propext / Classical.choice / Quot.sound, and rejects admissions, custom axioms, unsafe declarations and native_decide in the proof source. The independent arithmetic checker runs both normally and with Python optimization.

The dedicated workflow checks out the exact source SHA for either a push or a pull request, verifies HEAD, and uploads logs and source hashes. Workflow existence and a queued job do not constitute a successful build.

## Falsifiers

The checker includes a genuine closed-window collision, 3 = 1+2 inside [1,3]; an even-multiplier indexed-column collision [2,2]; missing energy and positivity assumptions; touching bands; duplicate entries within a band; and a missing step bound. A paired test keeps both individual band counts fixed while changing overlap and hence the union count.

Small complete subset enumerations select one band at the conservative constants. The checker reports that limitation explicitly. A separate sparse event test at p=3, T=2^4096 has 2586 changes and four actual selected centers, checked by five direct window recomputations; it enumerates no subsets at that scale. Its exact arithmetic was independently replayed with JavaScript BigInt. The Python checker now includes that case, but the expanded normal / -O runs await CI after a local execution timeout. The earlier 2500-window regression suite passed both modes before this extension. Finite tests do not imply the universal theorem.

## Prior art and attribution

van Doorn and Everts, *Smooth sums with small spacings*, [arXiv:2511.04585v1](https://arxiv.org/html/2511.04585v1), prove universal representation for a suitable larger ratio, including 6 for p=3, and density zero below p. The work here targets a quantitative lower bound at p. Initial exact-statement searches did not locate this critical-boundary bound; priority is **not established**.

The elementary binary-valuation, second-moment and greedy-packing ingredients are classical. The research candidate is their particular combination on moving arithmetic windows, including the arithmetic discharge of the motion bounds. It is not a claim to have invented those ingredients.

AI-assisted research. No external proof code was copied. A repository code license was not located in the initial audit; resolve licensing before external code reuse or upstream contribution. Keep the PR in draft until the exact final theorem builds and the literature review is complete.

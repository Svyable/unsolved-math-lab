# Finite endpoint ownership and moment/kernel bridge

**Scope: certified finite lemmas and independently replayed finite examples only.** No improved Erdős #30 coefficient, inverse completeness, asymptotic profile exclusion, or submission.

## Reusable Lean interface

[EndpointOwnership.lean](EndpointOwnership.lean) uses a list of positive-difference owners, partitioned by whether their endpoints share a component label. The abstract pointwise hypothesis is total multiplicity at most one at every distance; no realizability of an arbitrary ledger is asserted.

For internal and cross multiplicities I and X, total multiplicity is I+X. The kernel-checked collision split is C(I+X,2)=C(I,2)+C(X,2)+IX (where collisions is defined recursively). Under the pointwise cap, every strict hole is either globally missing or cross-owned, disjointly. Consequently for nonnegative integer weights the exact identity is

    weighted strict holes = weighted globally missing + weighted cross ownership.

The conditional gap-transfer theorem requires a strict-hole lower bound exceeding the cross budget by the desired gap. Neither this lower bound nor that cross budget is asserted for asymptotic Sidon profiles.

The second certified bridge is the natural-number inequality

    H^2 <= 2 H (H-d)_+ + d^2.

Summed over selected distances it gives a lower bound on triangular kernel mass from their second moment. Selection of distinct globally missing distances and a uniform moment gap in the actual profile are external obligations.

## Finite regression

The actual labelled witness has coordinates (2,10,12,35,37,38,42,45,51), with the first two and last two marks as endpoint components. Kernel evaluation checks 36 pairs, three marks in each consecutive length-19 block, no three-term arithmetic progression, unique internal differences throughout the finite window, zero strict holes through distance 8, and a repeated difference 2. The collision-pair decomposition is 0 internal/internal + 5 internal/cross + 3 cross/cross = 8. This is a counterexample to the sufficiency of the weakened finite diagnostic, not to the full asymptotic profile theorem.

The independent [Python replay](fang_ownership_replay.py) enumerates the smaller block-law example: 100 draws, 66 non-Sidon, 16 zero strict holes at distance 1, 14 both. It also verifies the length-19 witness. These are finite checks, not a proof about every member of the distribution at arbitrary scale.

Provenance: inspired by Fang, Hexagon 2612.01079v1, Dec 10 2026, §2 (AI-assisted; human verification not claimed), https://hexagonmath.org/2612.01079v1, and the strict-hole diagnostic in PR #29. The exploratory normalization and asymptotic discussion remains available at [the original research commit](https://github.com/Svyable/unsolved-math-lab/blob/b2d631f32b1087e65193b0f38c4883e463ba3191/research/sidon-three-defect/FANG-OWNERSHIP-STRESS.md); it is not part of the certified deliverable.

## Acceptance gate

Pinned Lean 4.35.0-rc2, warnings as errors, no admitted proof tokens, complete named axiom audit restricted to propext, Classical.choice and Quot.sound, and successful independent Python replay. [Prior exact-head CI receipt](https://github.com/Svyable/unsolved-math-lab/actions/runs/48704377374) audited all 27 declarations at commit 27854c72ae2b1d73651486c851cafdcdf6121c46. The same gate runs on the merge candidate.

Run `python3 research/sidon-three-defect/fang_ownership_replay.py` or `lean -DwarningAsError=true research/sidon-three-defect/EndpointOwnership.lean`.

**Open:** actual Sidon/HZ profile adapter, uniform positive global defect, inverse completeness, fixed epsilon below the symmetric-method ceiling. No promotion of these obligations.

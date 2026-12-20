# Removing the numerical disk predicates from the 291 rows

This supersedes the disk-count status in [WINDOWS.md](WINDOWS.md) for
k = 10 through 300. The separate sweep through 5000 remains external.
The target, placement range and strict counting convention are unchanged.

## What is proved

* `EccentricPolya.Miller.ledgerOK` checks the integer recurrence for
  2679 endpoints. Zero is a rejection sentinel, including for ambiguous signs.
* `charged` checks all rows against the tree, allowing only seven explicit
  closed radius strips as alternatives. `getSound` needs no ordering
  assumption about the tree. Both keys must be found with positive counts.
* `readSound` lifts every accepted computation to every real sequence
  satisfying the stated top condition and recurrence under DiskLaw.
* `EccentricPolya.Miller.through300` consumes the old schedule with all
  16479 disk comparisons discharged. Its assumptions are DiskLaw, the
  angular bound, bracketing and the polynomial strip bounds. In particular
  it is **conditional**. No numerical disk oracle occurs in its hypotheses.

The untrusted generator uses the earlier series calculation to propose
counts, plus the order floor(2√s)+32. The order margin is a search choice.
Lean checks the actual inequalities and signs. It never assumes 32 suffices.
The checks reject a corrupted count and a too-short recurrence.
All data are regenerated from chain_inputs.txt. The workflow
[replays the modules](../../.github/workflows/eccentric-polya.yml)
with leanchecker.

## Analytic interpretation of DiskLaw, outside Lean

Let q = 10⁶, s = p/q > 0, x = 2√s, and F(p) be the unit disk Neumann
count strictly below 4s. For M = n+1 > x put

    W_j = q^(M-j) s^(-j/2) J_j(x)      (0 ≤ j ≤ M).

[Bessel recurrences](https://dlmf.nist.gov/10.6) give
W_(j-1) = q (j W_j - p W_(j+1)). The derivative has the sign of
j W_j - 2p W_(j+1) for 1 ≤ j < M. For j ≥ M both J_j(x) and J'_j(x)
are positive, by the positive initial expansion and
(y J'_j)' = (j²/y-y) J_j up to x. At M the recurrence and derivative
identities give

    q M W_M / 2 < W_(M-1) < q M W_M.

Hence (W_(M-1),W_M) is a strictly positive linear combination of
(qM,2) and (2qM,2). Propagate those integer pairs independently.
Whenever the signs of both the value and derivative agree across the
two rays, every interior combination has those same nonzero signs.
This works for arbitrary positive coefficients, with no rounding.

Let z_j be the number of positive zeros of J_j below x. By
[interlacing](https://dlmf.nist.gov/10.21), when Clear holds,
z_j - z_(j+1) equals the sign-change indicator for consecutive orders.
The positive derivative zero count at order j≥1 equals z_j plus one
if J_j and J'_j disagree. The radial sector contributes 1+z_1.
Summing with multiplicity two gives exactly tally, which adds 2j+1
per order flip and 2 per derivative disagreement. No endpoint equality
is silently decided. Clear is a conclusion of downSound for accepted data.
The identification of the disk spectrum, Bessel identities and
interlacing remain external. The strip computations in strips.py
and variational bridge are also external.

## Next boundary

The outstanding finite computations for 10–300 are the seven strip
proofs over 27 displacement cells. Neither these rows nor their analytic
interpretation yield an all-index cutoff uniform as the radius tends to one.

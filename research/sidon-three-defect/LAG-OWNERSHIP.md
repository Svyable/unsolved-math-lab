# Rank ownership: a Singer-independent microscopic transport law

Status: written asymptotic proof, exact finite replay, Lean finite lemmas
submitted to warning-as-error CI; see commit-specific results. No new bound
on the Sidon extremal coefficient. This refines the middle-fill problem
without assuming proximity to a cyclic perfect core.

## Exact finite specification

Let B={b_1<...<b_n} be any integer Sidon set, D its positive distance
inventory, and D_r the subset realized by pairs with index separation at
most r, 1<=r<n. Put k_r=rn-r(r+1)/2, L=b_n-b_1, and use any integer
threshold T. Distinctness of distances gives |D_r|=k_r. Set

    C_r(T) = sum_{d in D_r} (d-T)_+
           + sum_{d in D minus D_r} (T-d)_+.

This is a weighted cost of using a long label at low rank or a short label
at high rank. For any T the exact identity is

    C_r(T) = sum_{d in D_r} d - T k_r + sum_{d in D} (T-d)_+.

The last term depends only on the complete inventory, not its assignment.
The middle term fixes the count. Summing over each index separation j
telescopes:

    sum_{d in D_r} d =
       sum_{j=1}^r [sum of the j largest b - sum of the j smallest b]
       <= r(r+1)L/2.

These identities remain valid for variable r,T and empty inventories
where applicable (rank formula requires r<n). The exact telescoping sum,
rather than its upper bound, can be used in a certificate.

## A universal 1/24 law, conditional on minimal-width endpoint packing

Take m=sqrt(N). Assume the exact hypotheses of MEAN-SPACING-TRANSFER.md
for minimal-width endpoint carriers (both limiting widths one), so
|B_N|/m -> 1 and the positive bulk distance measure
m^(-1) sum_{d in D} delta_{d/m} converges vaguely to min(s,1) ds
on [0,infinity). This is a written prerequisite, not a Lean premise
already discharged by this branch.

Fix any integer r>=1 and take T=floor((r+1/2)m). Then

    C_r(T)/m^2 -> 1/24.

Proof: by the prefix law, the available labels below T have asymptotic
count rm and total length
m^2[r(r+1)/2 - 1/24]. Indeed
int_0^(r+1/2) min(s,1) ds = r and
int_0^(r+1/2) s min(s,1) ds = r(r+1)/2 - 1/24.
The first and last r points of B_N lie at o(N) from the corresponding
endpoints. Otherwise removing at most r-1 extreme marks leaves
(1+o(1))sqrt(N) Sidon points in an interval of length <=(1-delta)N
for a fixed delta>0, contrary to the classical leading upper bound.
Consequently the telescoping sum divided by m^2 tends to r(r+1)/2.
Since k_r/m -> r, insertion in the finite ledger gives the limit.
The prefix weighted test is continuous with compact support and the
cutoff count and moment follow by the atomless limiting measure.
No claim of uniform convergence when r grows with N.

An immediate tail restriction: at every fixed rank cutoff and fixed eta>0,
the total number of labels assigned on the wrong side of the threshold
by at least eta*m is at most (1/(24 eta)+o(1))*m.

There is also an unweighted bound: the numbers P,Q of selected labels
strictly above T and unselected labels at or below T differ by o(m).
Distinct integer labels force cost >= P(P+1)/2+Q(Q-1)/2. Thus each is at
most (1/sqrt(24)+o(1))*m. The count bound is not the same as the weighted
law and is weaker.

## Why this is not yet a contradiction

The independent one-point-per-cell jitter model used in
MEAN-SPACING-TRANSFER.md also satisfies the 1/24 law at every fixed rank.
With stationary uniform offsets U_i, lag j produces distance
j+U_{i+j}-U_i. Only lag r and r+1 can cross the threshold r+1/2.
The triangular offset-difference density gives
int_(1/2)^1 (t-1/2)(1-t) dt = 1/48 on each side.
Thus pair density plus rank-transport cost alone still does not exclude
the model. It is not an integer Sidon model: no global uniqueness of all
integer differences is enforced.

The useful new constraint is simultaneous rank ownership *with arithmetic
compatibility*: an actual ordered gap list g_i must use disjoint labels
for g_i, g_i+g_(i+1), ..., and longer consecutive sums. A small exact
obstruction is that the first four positive integers cannot be the four
gaps of such a list. All adjacent pair sums would need to exceed four.
The gap one can only neighbor four and must sit at an end; the opposite
pair consists of two and three, repeating the first two-step sum five.
The Lean lemma checks the general arithmetic statement, and all 24
permutations are replayed. This is an illustrative finite obstruction,
not evidence of a positive limiting cost gap.

## Ranked handoff

1. Under the minimum-width carrier hypotheses, rule out an integer
   collision-free joint assignment of consecutive-sum labels obeying all
   the rank ledgers and the endpoint-owned complement. A concrete sufficient
   contradiction is a fixed rank cutoff with a positive normalized cost
   excess above 1/24 forced by those extra arithmetic constraints
   (without assuming the rank-transport law itself as an extra input).
   Alternatively produce an actual integer Sidon family satisfying them.
2. General endpoint widths can exceed O(m); the min(s,1) law and 1/24
   constant do not transfer to that case. A uniform version must use
   the actual endpoint autocorrelation, or eliminate broader carriers.
3. The full all-epsilon upper and lower bounds remain beyond this reduction.
   No Singer-proximity hypothesis is used here, and no external submission.

## Verification

Local exact replay: 1,340 Sidon sets anchored at zero in [0,18],
78,721 rank/threshold checks, 55,596 strict telescoping bounds, 1,000 exact
rational integral identities. Run python3 lag-ownership-replay.py.
Lean uses core only, pinned 4.35.0-rc2. The finite inventory ledger,
conditional transport budget, and rank-two bound are in LagOwnership.lean.
The first CI attempt proved the three ledger declarations (propext and
Quot.sound) but failed the one-element base case a<=2a of the rank-two
lemma; repaired with omega, with no admissions. The finite Sidon
geometry for arbitrary rank, asymptotic convergence, and continuum
control are written mathematics rather than kernel-certified results.

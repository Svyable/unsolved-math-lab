# A joint microscopic-cluster budget for large Sidon sets

## Theorem

Let A_N be Sidon in [1,N] with size √N+O(N^(1/4)). Let E_1,…,E_r
be disjoint subsets of A_N, where r is fixed. Suppose each diameter
is o(N^(3/4)), and |E_i|/N^(1/4)→α_i∈[0,∞). Then

    Σ_i α_i² ≤ 1.

In particular the two endpoint concentrations from the
[boundary inverse theorem](BOUNDARY-RENEWAL-INVERSE.md) spend
the entire budget: their limits are both 1/√2. A third disjoint
cluster of diameter o(N^(3/4)) cannot contain a positive multiple
of N^(1/4) points along a sequence saturating the current bound.
Equivalently, any such third cluster has o(N^(1/4)) points; if
necessary pass to a subsequence and truncate the putative third
cluster to a fixed positive multiple of N^(1/4).

## Finite deletion inequality

Let B be a subset of a Sidon set, contained in an interval of n
integers, with k points. A finite set F of positive distances
disjoint from the internal difference set of B gives, for every
positive integer window width h,

    k² ≤ (n+h−1) [1+(k−1)/h − (2/h)Σ_{d∈F}(1−d/h)_+].

Indeed convolve B's indicator with the normalized h-point boxcar.
The ℓ² norm squared is at least k²/(n+h−1) by Cauchy–Schwarz.
The diagonal contributes k/h. Each present positive difference
contributes twice (1−d/h)_+/h, and is used at most once. Sum over
all positive differences, then subtract the contributions of F
to obtain the inequality. One can include differences within the
deleted points or between deleted and retained points, because
the original Sidon set uses a distance only once.

## Proof of the budget

Delete E_1,…,E_r to form B; then k=√N+O(N^(1/4)).
Put in F all internal positive differences of each E_i. They
are mutually disjoint and absent from Δ(B). Write d_max for the
largest cluster diameter and choose integers h with
max(d_max,√N)=o(h) and h=o(N^(3/4)), possible by the hypothesis.
In the finite inequality use n=N. Rearranging gives

    2Σ_{d∈F}(1−d/h)_+ ≤ k−1 + h(1−k²/(N+h−1))
                     = √N+o(√N).

The last term involving h is O(h N^(−1/4)+h²/N)=o(√N).
Each distance in F is o(h), uniformly, so the left side is at
least (1−o(1))Σ_i |E_i|(|E_i|−1). Divide by √N and take the
limit.

## Equality forces the middle to fill the holes

If the cluster budget is saturated (Σ_i α_i²=1), fix any h as in
the proof. The internal cluster differences alone contribute
(1/2+o(1))√N to the weighted sum. The inequality leaves only
o(√N) for *every other* distance absent from Δ(B) with d≤h/2:
each such distance has weight at least 1/2 and can be added to F.
In particular:

- Apart from o(√N) holes, every positive distance ≤h/2 is either
  a cluster-internal distance or is realized by a middle pair.
- There are only o(√N) cross pairs with one endpoint in the deleted
  clusters and the other in B at distance ≤h/2. Sidon uniqueness
  makes their distances distinct and absent from both ledgers above.

These are rate statements for the actual middle: merely staying
Sidon and dodging the forbidden list is not enough. The middle must
also nearly fill its complement at each admissible intermediate
scale. The argument uses no assertion about the realizability of
a hypothetical continuum profile.

## Scope and exact checks

The budget constrains the whole middle, not just whether it
avoids the original endpoint differences. It gives no stricter
coefficient by itself: a nearly uniform middle need not form
any third microscopic cluster. The next measurable question is
whether near-saturation of the budget forces an unavoidable
loss in the middle **across several window widths**, even when
no single additional cluster is present. The
[sparse placement construction](ENDPOINT-REALIZABILITY.md) does
not meet the bulk-size hypothesis and is consistent with this
theorem.

Run `node bulk-budget-replay.mjs`. It checks 11,232 exact finite
cases with two endpoint strips and with deleted–retained distances
included in F. The finite identity and asymptotic consequence are
written proofs, not Lean-checked or a priority claim.

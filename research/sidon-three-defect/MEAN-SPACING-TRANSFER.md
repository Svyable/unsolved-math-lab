# Mean-spacing transfer: endpoint autocorrelation dictates the middle

## Spec

Write \(m=\sqrt N\). Let \(A_N\subset[1,N]\) be integer Sidon, \(|A_N|=m+O(\sqrt m)\). Delete two endpoint sets \(E_{L,N},E_{R,N}\) in strips of width \(o(m^{3/2})\) at opposite ends, each of size \((1/\sqrt2+o(1))\sqrt m\), and call the remaining set \(B_N\). These are the saturated cluster hypotheses in [the joint budget](BULK-CLUSTER-BUDGET.md); no numerical estimate of the sharp Sidon coefficient is used below.

Assume in addition that the endpoint sets, each measured in its own inward coordinate, have tight rescaled measures (divide distance by \(m\) and give each mark mass \(m^{-1/2}\)) converging to finite \(\mu_L,\mu_R\). Then the positive bulk differences at scale \(m\), each given mass \(1/m\), converge vaguely on \([0,\infty)\) to
\[
  ds-\tfrac12\sum_{i=L,R} (|x-y|)_*(\mu_i\otimes\mu_i).
\]
The \(1/2\) converts ordered to positive unordered pairs. Under minimum-width endpoint packing (\(n_i/m\to1\)), this is exactly \(\min(s,1)\,ds\). A stationary point process realizing all of this special-case pair law exists. It is **not** an integer Sidon construction.

## Proof of the transfer

For fixed \(T>0\) take an intermediate width \(h\ll m^{3/2}\) with \(h\gg m\) and \(h\) much larger than both endpoint diameters. In the cluster budget, endpoint-internal differences already contribute \((1/2+o(1))m\) in boxcar weight. Thus there are only \(o(m)\) holes in the full set's difference inventory, and only \(o(m)\) cross differences (between distinct pieces), below \(Tm\). More explicitly, in this range each such missing-from-\(B_N\) distance has weight at least \(1/2\). Distances between opposite endpoint sets are beyond \(Tm\) for large \(N\).

At each positive integer distance the bulk, endpoint-internal, cross and hole indicators sum to one. Test this identity against a continuous function supported in \([0,T]\). The full integer lattice term is a Riemann sum tending to \(ds\); cross and hole terms vanish. For the endpoint term, the product measures converge weakly by tightness and convergence of the factors. Testing with \(\varphi(|x-y|)\) gives the claimed pushforward. Removing the diagonal costs at most \(\|\varphi\|_\infty\,|E_i|/m=o(1)\). This also proves the limiting measure is nonnegative. It is not necessary to assume pointwise convergence of individual difference indicators.

Under the minimum-width hypothesis, [the finite packing and equality argument](MICROSCOPIC-PACKING.md) forces both endpoint measures to be \((1/\sqrt2){\bf1}_{[0,1]}dx\). Their combined unordered difference density is \((1-s)_+\) on the positive line. Consequently for every fixed \(t>0\), the number of positive bulk differences at most \(tm\), divided by \(m\), tends to \(t^2/2\) if \(t\le1\) and \(t-1/2\) if \(t\ge1\).

## Entire window-variance curve, not just a bound

Let \(X_c=|B_N\cap[c,c+h-1]|\) for \(2-h\le c\le N\), \(h=\lfloor tm\rfloor\), and let \(V_h=\sum_c(X_c-\bar X)^2\), with \(\bar X=h|B_N|/(N+h-1)\). Each pair of separation \(d\) occurs in exactly \((h-d)_+\) windows. Therefore
\[
 V_h=h|B_N|+2\sum_{d>0}(h-d)_+\,r_{B_N}(d)
                      -(h|B_N|)^2/(N+h-1).
\]
Since \(N=m^2\), \(|B_N|/m\to1\) and \(h/m\to t\), the transfer gives
\[
 {V_h\over m^2}\ \longrightarrow\
 v(t)=t-2\int_0^t (t-s)(1-s)_+\,ds
 =\begin{cases}t-t^2+t^3/3&0<t\le1,\\1/3&t\ge1.\end{cases}
\]
Thus minimal-width endpoints impose a rigid microscopic repulsion law and a finite variance plateau. Neither forces a contradiction at the level of averaged two-point statistics.

## Exact model that passes the two-point test

Place one independent uniform point in each unit interval of a translated lattice; take the common phase uniform on \([0,1)\). For two locations separated by \(s>0\), the phase puts them in distinct cells with probability \(\min(s,1)\). Given the phase and distinct cells the ordered two-point intensity is one, and otherwise zero. This realizes the very same density and variance curve. The model is classical: see Torquato–Stillinger, [Local density fluctuations, hyperuniformity, and order metrics](https://arxiv.org/pdf/cond-mat/0311532#page=34), §V A. The bridge here is the derivation of its pair law from the two Sidon endpoint carriers and short-difference saturation, not a new claim about the process.

This falsifies a proposed obstruction based only on nonrealizability of the limiting bulk pair density or the associated mean-spacing window variance. It does **not** prove saturation possible, periodic or integer Sidon realizability, a strict coefficient gap, or tightness of endpoint carriers in general. In particular the grid replay samples a model with distance multiplicities, not a family of Sidon rulers.

## Verification and next gate

Run `node research/sidon-three-defect/mean-spacing-replay.mjs` for exhaustive integer ledgers and window moments plus the exact jittered-grid ensemble. The core-only `MeanSpacingLedger.lean` verifies the pointwise arithmetic. The Mathlib companion `MeanSpacingCounts.lean` verifies the actual interval cardinality, the number of phases with distinct grid cell indices, and the positive-distance ledger as a partition of ordered pairs. The left and right internal counts are separate: a pair spanning opposite endpoint strips counts as cross. These six audited count declarations passed Lean 4.35.0-rc2 with Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` and standard axioms only. Reproduce with `lake env lean -DwarningAsError=true <path>/MeanSpacingCounts.lean` in a Lake project pinned to that Lean and Mathlib revision, building `Mathlib.Data.Int.Interval`, `Mathlib.Order.Interval.Finset.Nat`, and `Mathlib.Data.Finset.Prod` as needed. See `mean-spacing-counts-lean.log`. The finite sum over distances, limit transfer, and random-process argument remain written proofs, not kernel-checked. No priority claim.

**Next task for Muse:** test a genuinely joint constraint that mixes endpoint–middle differences with **three** local middle marks while retaining integer difference uniqueness. A test using only this limiting middle pair density or its window variance cannot exclude the minimum-width case. Do not assume general endpoint carriers have bounded width on the \(m\) scale.

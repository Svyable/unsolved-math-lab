# Inverting the Sidon variance deficit: uniform bulk density and no transition-scale gaps

## Statement

Suppose actual integer Sidon sets A_N in [1,N] approach Umaru's upper coefficient 2√2/3 as in [the boundary inverse theorem](BOUNDARY-RENEWAL-INVERSE.md). Use the same smoothing length M≈√2 N^{3/4}. Then:

1. **Moving bulk windows are uniform.** For any fixed R, on intervals of length at most RM whose distance from both endpoints divided by M tends to infinity, the mark count differs from k times the interval length divided by N by o(N^{1/4}), uniformly in the location and the length.
2. **No gap of transition scale survives.** The largest empty interval in the readout, including at its ends, is o(N^{3/4}). This is stronger than the order-N^{3/4} vacancy bound obtained from the one-window variance at critical size. It uses near-equality in the sharp smoothing bound, not just critical size.
3. **Quantitative bulk test.** In normalized coordinates, a bulk gap of width δ≤1 with baseline error at most δ/8 costs at least 15δ⁵/2048 of the normalized smoothing defect. This can be used before taking the saturation limit.

This is conditional on attaining or approaching the current coefficient; it neither constructs such Sidon sets nor proves a smaller coefficient. It uses Umaru's [pinned smoothing proof](https://github.com/hhmm-umr/finite-sidon-upper-bound/tree/d0fed5eb17a0426516170aabfd993b93ab1614cd) through the earlier written boundary inverse theorem.

## Backward proof: convert deficit directly to local mass

Scale lengths by M and normalize the mark-count measure μ by dividing by the projection amplitude kM/Q from the boundary-inverse proof, where Q/N→1. Recenter the boxcar variable by its fixed half-cell shift. Let S_r(u)=μ([u−r/2,u+r/2]), with endpoint conventions immaterial to integration in u. If w_r is the recentered reference and E=∫4r|S_r−w_r|² dr du, the previous residual estimate gives E=o(1). On points at least L in scaled units from the edges, |w_r−r|≤ε=O(2^(−L)) uniformly in r.

Let I=[a,b] be a test interval of length ℓ≤R, with its enlargement by η lying in this bulk region. Take 0<η≤1/2. For every η≤r≤2η, the integral of S_r over I enlarged by η is at least rμ(I): each mark in I contributes a full r. For I shrunk by η the integral is at most rμ(I): only marks in I contribute, each at most r. If the shrunken interval is empty, use the trivial μ(I)≥0. Integrate the brackets with weight 4r. The weight of that radius strip is 6η², and its integral against r is 28η³/3. Compare to the reference w_r, using Cauchy–Schwarz in (r,u) and then the uniform bound ε. Division gives

    |μ(I)−ℓ| ≤ 2η + (3√6/28)√(R+1)√E/η² + (9/14)(R+1)ε/η.

In the empty-shrunken case the lower-side discrepancy is already ≤2η. Choosing η=max(E^{1/6},√ε) for sufficiently small positive errors gives an O_R(E^{1/6}+√ε) modulus. The zero-error case follows by taking η down to zero. This argument does not assume that the centers stay fixed or any rate for the empirical boundary convergence.

## Stronger exponent for a gap and the ends

If I is empty of length δ≤1, every r∈[δ/4,δ/2] has at least δ/2 of centers in I for which S_r=0. If |w_r−r|≤δ/8, then w_r≥r/2 for all those centers. Integrating 4r(r/2)² over this rectangle of centers and radii gives E≥15δ⁵/2048. A larger gap contains a unit subgap to which the same test applies. Hence no positive-scaled gap can persist arbitrarily far from both boundaries.

For any sequence of gaps with lengths at least a fixed multiple of M, pass to a subsequence. Either a fixed-size central subgap is arbitrarily far from both boundaries in scaled coordinates, already impossible, or the gap has a positive-width subinterval in a bounded left or right scaled coordinate and at a positive distance from the origin. In the latter case the earlier vague boundary limit gives μ→(1/2)dU there. This measure gives positive mass to every positive-length open interval of (0,∞): for any t>0 a sufficiently high convolution power of the uniform [0,1] increment has positive density near t. A continuous nonnegative bump supported in the chosen subinterval contradicts its emptiness. This exhausts moving gaps, including those at the readout edges.

## Replay and next gate

Run `node research/sidon-three-defect/uniform-bulk-inverse.mjs`. It checks 2,721,180 exact interval/atom window brackets, 45,606 empty-window controls and the radius integration constants. The analytic estimate and links to the saturation profile are written, not Lean-certified.

A mass imbalance on any fixed-length moving bulk window now falsifies saturation. Global inequalities that only test the total defect or a single endpoint cannot see this. Next seek a **forced** moving-window imbalance from simultaneous near-complete short-distance coverage and the endpoint clusters (or build a near-full family meeting these necessary conditions). No improved upper coefficient is claimed.

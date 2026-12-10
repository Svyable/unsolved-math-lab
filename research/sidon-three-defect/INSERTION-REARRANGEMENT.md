# Rearranging the damaged matching vertices improves the insertion barrier

## Statement

In the same-circumference setting of [insertion matching](INSERTION-INTEGRATED.md), a perfect cyclic core D of size m has continuous interval discrepancy Δ. If deleting d marks permits one new mark x inside the circumference and the resulting readout is Sidon, then, whenever d≤m/8,

    (m−4d−4Δ)_+²/(8m) ≤ 4d−16d²/m+5Δ.

Consequently d≥(1/36−o(1))m uniformly in x and the cut across perfect cyclic cores. This strengthens the earlier (5−2√6)/4 coefficient. If x/v tends to 1/2 in the chosen readout, the limiting necessary deletion fraction is at least 1/20. These bounds are not statements about the best possible coefficients and say nothing about extension of the circumference.

## Proof

Write a=x/v and let G=g/v be the normalized piecewise-affine potential from the previous matching proof. On the left interval its pushforward of uniform measure has density 1/2 on [−a,a]; on the right it has density 1/2 on [−(1−a),1−a]. Thus for 0≤t≤1 the negative tail has uniform mass

    H_a(t) = [(a−t)_+ + (1−a−t)_+]/2 ≤ (1−t)/2.

Each tail consists of at most two intervals in the original domain, so its count in D is bounded by m H_a(t)+2Δ. For any damaged-vertex set of k marks, layer cake now bounds its total negative contribution by

    integral_0^1 min(k, m(1−t)/2+2Δ) dt ≤ k−k²/m + 2Δ   (k≤m/2).

This is less than the earlier per-vertex bound k, because the most negative marks cannot all have the same extremal potential. At most 4d vertices are damaged. Since k−k²/m increases up to m/2, the negative expense is at most 4d−16d²/m+2Δ if 8d≤m. The earlier distinct-witness argument gives intact potential at least (m−4d−4Δ)_+²/(8m) in the same normalized units. Total potential has absolute value ≤3Δ by the discrepancy bound for the two affine pieces and their jump. Subtracting the negative expense proves the finite inequality.

As m grows, Δ=o(m); set ρ=4d/m. Along any putative smaller-deletion subsequence one obtains (1−ρ)²/8≤ρ(1−ρ). Cancel the positive factor 1−ρ to get ρ≥1/9. Ratios d≥m/8 are already above the target.

If a tends to 1/2, use H_{1/2}(t)=(1/2−t)_+ instead, with uniform error at most |a−1/2|, by the Lipschitz property of positive parts. The negative expense at damaged fraction ρ is then bounded by m(ρ−ρ²)/2+o(m). The corresponding inequality gives ρ≥1/5. This quantifies why a central insertion is more expensive than the uniform estimate.

## Evidence and next gate

Run `node research/sidon-three-defect/insertion-rearrangement.mjs`. It uses the exact discrepancy of five small perfect cores, checks 196,048 potential tails, and checks the strengthened finite bound on 1,175 small-deletion survivors of the matching relaxation. `InsertionRearrangement.lean` checks the local interval-length inequality and the factored budget cancellation in Lean 4.35.0-rc2 with warnings-as-errors; both use only propext and Quot.sound. The layer-cake and matching composition are written, not Lean-certified.

The next bottleneck is the geometry of many insertions against a common deletion set; improving a single-insertion constant is not a route to a general #30 bound on its own.

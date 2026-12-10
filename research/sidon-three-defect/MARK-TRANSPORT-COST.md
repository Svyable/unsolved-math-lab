# Creating a saturated seam costs macroscopic transport of the marks

## Pinned statement

Take a perfect cyclic difference set D of m marks and circumference v=m²−m+1. Let I be the connected cyclic arc formed by the two endpoint strips at a chosen cut, of total width s=o(m^{3/2}). If a replacement B of size m has at least (√2−o(1))√m marks in I, then every bijection matching original marks to replacement marks has total circular travel at least

    (13/7680 − o(1)) m².

This holds uniformly over cuts, multipliers, and the replacement (even without requiring B to be Sidon). The scale m² is sharp for endpoint occupancy alone: at a proportion 1−o(1) of cuts, the minimum occupancy-only cost is (1/2+o(1))m², provided the arc has enough distinct target positions. The constant 13/7680 is not asserted optimal. Mark transport here is different from W₁ of signed *difference defects* in PR #48.

## Exact finite reduction

Use integer cyclic distance. Write I^{+t} for the set of positions at distance at most t from I, and let k be the required number of targets in I. Pick k final marks in I and record their k distinct sources. At least (k−|D∩I^{+t}|)_+ of these sources lie outside I^{+t}, and therefore must travel strictly farther than t. Summing over nonnegative integer t shows that every replacement costs at least

    L(D,I,k) = ∑_{t≥0} (k−|D∩I^{+t}|)_+.

This is exactly the sum of the k smallest distances from D to I. Without a Sidon constraint, and when |I|≥k, the lower bound can be attained within k(s−1): keep the sources already in I, map each other one among the k closest sources to a distinct vacant position in I, and leave all other marks unchanged. Moving to a chosen vacancy costs at most distance to I plus s−1 by the triangle inequality. Each actual move is into a previously unoccupied position.

## Uniform lower bound

The cyclic window variance for a perfect core is

    ∑_c (X_c−mH/v)² = (m−1)H(1−H/v).

An interval A of width w≤H is contained in at least H−w+1 windows of width H, so its core occupancy is at most

    mH/v + √[(m−1)H(1−H/v)/(H−w+1)].

Use H=⌊m^{3/2}/8⌋ and w≤⌊m^{3/2}/32⌋. The upper bound is at most (1/8+√(4/3)+o(1))√m ≤ (31/24+o(1))√m. This estimate holds for each I^{+t} until t=(1/64−o(1))m^{3/2}, since |I^{+t}|=s+2t in this range. Then k−|D∩I^{+t}|≥(√2−31/24−o(1))√m≥(13/120−o(1))√m. Layer cake proves the claimed cost.

## Typical cuts and exact scale without the Sidon constraint

The same conclusion works for k/√m→κ>0, with typical occupancy-only cost κ²m²/4. To see this, for bounded r≥0, take t=⌊r m^{3/2}⌋ and random cut. The mean of |D∩I^{+t}| is (2r+o(1))√m. Its variance is O(√m) (the preceding variance sum divided by v), so its ratio to √m converges in probability to 2r. For any fixed R>κ/2, the convergence is uniform on [0,R] in probability: apply Chebyshev at finitely many mesh points and then monotonicity between them, making the mesh arbitrarily fine. The occupancy at R exceeds k with probability 1−o(1), after which all summands vanish. Normalized by m², the layer cake converges in probability to the integral of (κ−2r)_+ over [0,R], namely κ²/4. The constructive overshoot k(s−1)=o(m²) does not change this value. Taking κ=√2 yields 1/2. This argument concerns ordinary sets of distinct integers, not a construction of Sidon extremizers.

## Evidence and next task

Run `node research/sidon-three-defect/mark-transport-cost.mjs`. Exact JavaScript checks cover 7,587 cut/window cases and 1,955,577 prefix counts on nine small prime-field perfect cores. The finite script checks the moment identities, the window bound, layer cake, and the constructive upper bound. The limit proofs are written, not Lean-certified.

This rules out a saturation construction built by an o(m²)-cost matching to any same-modulus Singer core; it does not rule out macroscopic transport. The next substantive test is whether preserving near-complete short differences forces displacement o(m²) relative to some perfect core, or whether one can falsify that with a near-saturated Sidon family. Translation controls from the previous note must be factored out by allowing the reference core to vary across translations. No claim of an improved Erdős #30 bound.

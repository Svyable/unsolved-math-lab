# A joint vacancy and short-hole budget at critical Sidon size

## Exact scope

Let B be an integer Sidon set in [0,v−1] with n points. For any h≥1, an empty interval of length g in this readout contributes at least (g−h+1)_+ times the squared mean to the window variance. The same variance is reduced by weighted holes among the positive distances less than h. These terms can be charged simultaneously, also for many disjoint gaps.

At v=m²−m+1 and n=m+(β+o(1))√m with 0≤β≤1, every empty interval has length at most (2√2−2β+o(1))m^{3/2}. Moreover, if the two endpoint clusters each have (1/√2+o(1))√m marks in strips of width o(m^{3/2}), then **interior** gaps whose two flanks of width m^{3/2}/1000 are disjoint from those strips satisfy the strictly stronger bound

    g ≤ (2√2−2β−1/2000+o(1)) m^{3/2}.

This is an interior-gap bound with explicit profile hypotheses, not an improved Erdős #30 coefficient or a result requiring a Singer reference core. In particular, it neither excludes transport far from every core nor asserts that an interior gap occurs.

## Finite joint inequality

For t=1−h,…,v−1 let X_t=|B∩[t,t+h−1]|. Put S=v+h−1 and μ=nh/S. Write W_h=∑_{1≤d<h, d absent}(h−d). Counting windows containing a point or an ordered pair gives

    ∑_t (X_t−μ)² = nh+h(h−1)−n²h²/S−2 W_h.

Each empty gap of length g_j contains (g_j−h+1)_+ disjoint-from-other-gaps window starts with X_t=0. Thus

    μ² ∑_j (g_j−h+1)_+ + 2 W_h ≤ nh+h(h−1)−n²h²/S.

If h=(c+o(1))m^{3/2} for fixed c>0, then μ=(c+o(1))√m and the right side divided by m^{5/2} tends to c+c³−2βc². For one gap, divide by c² and add its h term to obtain g/m^{3/2}≤1/c+2c−2β+o(1), or trivially g<h. Take c=1/√2. This avoids replacing linear distance multiplicities by cyclic ones.

## Saturated endpoints enforce a real interior penalty

Set w=⌊m^{3/2}/1000⌋. Any strip of width w disjoint from the two endpoint clusters has fewer than (1/3+o(1))√m marks. Otherwise retain a subcluster of ⌊√m/3⌋ along a violating subsequence and delete it and the two endpoint clusters. Apply the [finite deletion inequality](BULK-CLUSTER-BUDGET.md) to the remaining set at H=⌊m^{3/2}/40⌋. Charge all three disjoint sets of internal distances. The normalized weighted cluster contribution, with weight 1−d/H and both orientations counted, is at least

    1 + (1/9)(1−40/1000) − o(1) = 1 + 24/225 − o(1).

Here the two endpoint clusters contribute 1 altogether because their widths are o(H). The remaining set has size m+(β−√2−1/3+o(1))√m, so the deletion budget divided by m is

    1 + 1/1600 + (√2+1/3−β)/20 + o(1)
      < 1 + 1/1600 + 7/80 + o(1).

The first expression is strictly larger. This excludes the putative extra cluster. All estimates are uniform over strip locations; the strip may vary with m.

Now put h≈m^{3/2}/√2. If g≥h, the w windows immediately before the run of completely empty windows can see only the w-point flank to the left, since their right endpoints fall inside the gap. The w immediately afterwards can see only the right flank. These are 2w distinct window starts, none already counted for that gap. Each count is at most (1/3+o(1))√m by the prior paragraph, so their joint variance cost is at least

    [2(1/1000)(1/√2−1/3)² − o(1)] m^{5/2}.

After dividing by c²=1/2, this subtracts (4/1000)(1/√2−1/3)²>1/2000 from the gap bound (use 1/√2>7/10). If g<h the claimed stronger bound already holds for β≤1. The proof uses no assumption on the number of missing distances, which can only strengthen the finite inequality.

## Checks and next step

Run `node research/sidon-three-defect/critical-vacancy-budget.mjs`: exact replay of 2,983 Sidon sets, 36,045 variance identities, 39,296 void windows and 36,055 flank constraints; two strict rational constants are checked separately. The asymptotic proof is written, not Lean-certified.

This blocks the previous large-empty-arc example from the critical-size regime and explains the obstruction to an almost-maximal *internal* gap after spending the endpoint-cluster budget. It is not yet a proximity theorem. Next: replace the hypothesis of one empty interval by a quantitative deficit in several adjacent intervals, then test whether a large mark transport distance can occur without exceeding that more general budget.

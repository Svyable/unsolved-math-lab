# Finite transfer for Erdős 30

Source: direct finite argument motivated by the stationary spacing note at
bbb6a00a23a6312c597a1c69b01053708f92ce5c. No priority claim.
Lean 4.36.0 with Mathlib v4.36.0, run
`lake env lean -DwarningAsError=true FiniteLag.lean` in a Mathlib environment.
Six declarations audited locally. Applications and limits below are written.

## Fixed grid

Partition into n cells of integer width w > 0. Keep one mark from each
occupied cell, writing it as iw+u(i). Fill empty cells arbitrarily for
notation. If there are H empty cells and K marks, the exact deletion cost
is K-n+H. For 0 < m < n the remaining t lag-m pairs satisfy
t >= max(0,n-m-2H) by losses. Their positive differences are distinct
by Sidon, hence so are their signed deviations from mw. The lemma tent
bounds the sum of (r-|deviation|)_+ by r² by counting integer layers.
Choosing r=floor(t/2) gives displacement and transfer.

Write S for the sum of absolute offset changes on these pairs. Then
4S >= t²-1. For t > 0 the empirical offset statistic satisfies

    1/6 - S/(2wt) <= 1/6 - t/(8w) + 1/(8wt).

Thus for n/w -> 1 and H=o(n) the ceiling is 1/24+o(1) uniformly for
1 <= m <= M=o(n). Even with arbitrary imputation on missing pairs the
denominator n-m gives the upper bound 1/6-(t²-1)/(8w(n-m)).
This statistic need not equal the finite full triangle discrepancy.

## Reverse test

For k+1 ordered marks of span L, take the k distinct adjacent gaps g.
At each of w shifts of the infinite integer grid delete all but one mark
per occupied cell. The deletion count equals the number of adjacent pairs
sharing a cell, since a cell with b positive occupants contributes b-1.
A gap g shares a cell at exactly max(w-g,0) shifts by counting the
possible residues of its left mark. Thus phaseLoss gives the mean deletions

    D_avg >= (k²-1+4kw-4L)/(8w).

For w~k and L~k² this is at least (1/8-o(1))k. Even the fraction of
shifts deleting at least k/16 is at least 1/15-o(1), since D <= k.
This rules out uniformly negligible defects over shifts. It leaves open
an exceptional good shift. The summation inequality is formalized, the
grid interpretation is written.

## All pairs

Take s to be all ordered increasing pairs, d their positive differences.
For T(x)=sum (x-d)_+, curvature gives
T(x)+T(x+2w)-2T(x+w) <= w² for all natural x,w.
Hence W(x)=x(x-1)/2-T(x), the actual triangular missing mass, is convex
on every integer progression. No cell, boundary or stationarity assumption
is needed. Its curvature equals missing tent mass by subtraction from
the full positive lattice. This bypasses deletions for curvature only.

The coefficient problem needs a quantitative lower bound. For example
the target in GLOBAL-TRIANGLE-GAP.md requires 10s W(M) >= M² at its
specified scale. Convexity alone admits W identically zero, and the
phaseLoss inequality lower-bounds present adjacent mass, in the wrong
direction for that target. No improvement of 2√2/3 follows here.

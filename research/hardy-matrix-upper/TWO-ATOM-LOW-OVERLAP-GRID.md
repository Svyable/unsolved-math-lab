# Directed two-residual exclusion of small second atoms

Use the compact Gaussian Hardy reduction from Kovalev §6 (arXiv:2607.17373)
and the same normalization as [the saddle test](TWO-ATOM-SADDLE.md).
No interior critical profile with two unequal atoms and positive dust has

    1/8300 ≤ s ≤ 1/28,     1/20000 ≤ y ≤ 1/32.

Combined with the earlier cutoffs, the remaining two-atom maximizers have
**1/32 < y < 15/32**. This is a stationary-set exclusion, not a
global optimizer or a sharp Hardy constant.

## Exact test

Let a=EU, B=E[(1+U)/(1+yU)], J=E[U(1+U)/(1+yU)] with U=t² and density
proportional to f(t)=exp(−st²/2)(1+t²)^(-3/2)(1+yt²)^(-1/2).
Stationarity requires a[1+yB²+s(1+a)²]=2 and J=aB³.
Compute J directly to avoid subtracting 1+a−B and dividing by y.
The three moments decrease in s and y: the density ratio when raising
one parameter is decreasing in U, and the integrands are increasing
in U for y≤1. The B and J integrands also decrease pointwise in y.

On a rectangle use lower-left moment upper bounds A,B₊ and upper-right
moment lower bounds a₋,B₋,J₋. Reject whenever the first expression cannot
equal 2 using monotone moment and coefficient bounds at the corners.
Otherwise reject when J₋>A B₊³. All comparisons are rational and strict.
This gives 1,771 tested cells, 886 accepted leaves (391 by the first
test and 495 by the second), depth 17, 1,038 evaluated corners. The
smallest positive J-margin on a second-test leaf exceeds 0.0002350.

## Directed integration

Use the dyadic outer grid of [the high-overlap test](TWO-ATOM-HIGH-OVERLAP-GRID.md)
with denominator 512, endpoint 1024, and 5,633 mesh nodes. The two base
integrands f and f(1+t²)/(1+yt²) decrease on this range; bound each by
outward-rounded endpoint rectangles and the t²-weighted versions by
multiplying these endpoint bounds by the exact integral of t² per cell.
The latter avoids assuming the weighted integrands are themselves
monotone. The larger tail integrand, t² f(1+t²)/(1+yt²), is bounded by
t exp(−st²/2), whose integral past 1024 is exp(−s·1024²/2)/s
<10⁻¹⁴ on the rectangle; the other three are bounded by the same
majorant there. Integer square roots and outward power rounding for exp
are as in the high-overlap replay. No floating point criterion accepts
a cell. Splitting uses exact dyadic rational coordinate endpoints.

Run `node research/hardy-matrix-upper/two-atom-low-overlap-grid.mjs`.
The proof is written and the exact arithmetic replay ran successfully,
not Lean-certified. Next: certify all stationary candidates in the
new compact interval, either by sign exclusion or by sending all
surviving parameter cells into a certified saddle region. The small
residual near the floating scout is not resolved by this grid.

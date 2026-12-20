# Disk windows and the obstruction at 41

Unit outer disk, hole radius 0 < r < 1, arbitrary center displacement
|d| < 1-r. Count Neumann eigenvalues strictly below the energy, with
multiplicity and zero indexed by 0. The goal is (1-r²) μ_k < 4k for k ≥ 1.

Write D(s) for the unit disk count below 4s, t = kr²/(1-r²).
Restriction to the two pieces preserves total energy and mass.
The min-max principle on the direct sum therefore gives
D(k+t) ≤ N_Ω(4(k+t)) + D(t), since r²(k+t) = t.
It suffices to have D(k+t) > k + D(t). No offset appears in the test.

## What is checked

* Lean Window.sound handles arbitrarily many splits. Each closed leaf [l,u]
  pays for both endpoints by D(k+l) > k+D(u). Window.threshold lifts
  this to all r ≤ R given monotonicity, the cut and indexing implications.
  The shared seam is deliberately covered twice, never counted twice.
  Window.obstruction rules out every such tree containing a failing point.
* Window.flipLedger proves the telescoping integer sum below (index i=m-1).
  Window.bandCutoff gives exclusive K = 2^47 n^5 + 1 on n(1-r) ≥ 1,
  conditional on k(1-r)^5 ≤ 2^47 for a failure. This does not bound K
  as r tends to one.
* Run `python3 research/eccentric-polya/disk_windows.py` for the separate
  integer interval computation. It regenerates every leaf from these inputs.
  The endpoint counts, analytic Bessel facts and spectral interpretation
  are outside Lean. No concrete Cover is claimed in Lean.

| inclusive indices | R | leaves | maximum halving depth |
|---|---|---:|---:|
|10–499|3/8|20659|3|
|500–999|13/20|274416|0|
|1000–1999|2/3|1200001|1|
|2000–5000|18/25|11307588|0|

The initial intervals are consecutive unit intervals up to kR²/(1-R²),
with the last optionally rounded out. At k=41 and t=711/100 the counts
are 12 and 53. Thus r²=711/4811 defeats even pointwise strict surplus.
The actual punctured drum may have extra modes.

## Endpoint computation

For s>0 put x=2√s and B_m=s^(m/2) J_m(x).
Evaluate B_0 and B_1 from the series
s^m/m! times the sum over j≥0 of (-s)^j m!/(j!(j+m)!).
At N=bits+floor(x)+1 the normalized tail starting at term N
lies in [0,1] by alternating decreasing magnitudes. Apply
v ↦ 1-s v/(j(j+m)) for j=N down to 1 with denominator 2^bits,
rounding each lower bound down and upper bound up.
Propagate B_(m+1)=m B_m-s B_(m-1). The derivative has sign
of 2s B_(m-1)-m B_m. Ambiguous signs trigger a retry or a hard error.

For m≥1 let z_m count positive J_m roots below x. At m>x neither
J_m nor its derivative has a positive zero up to x, by integrating
(y J'_m)'=(m²/y-y)J_m from zero while J_m is positive.
By interlacing (https://dlmf.nist.gov/10.21), z_m-z_(m+1)
is one exactly when consecutive orders disagree in sign, otherwise zero.
The derivative count is z_m plus one if J_m and J'_m disagree.
The radial sector contributes 1+z_1 since J'_0=-J_1. All positive
orders have multiplicity two. Each flip at m therefore adds 2m+1,
each derivative disagreement adds two. At s=0 the strict count is zero.

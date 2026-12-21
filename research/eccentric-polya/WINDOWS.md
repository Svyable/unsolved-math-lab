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

## Moving the energy closes the gap at 41

The pointwise test above insists on the Pólya energy. Instead, write
q = 10^6 and F(j) = D(j/q). For t > 0 and u ≥ 0 with F(t) > k+F(u),
bracketing gives μ_k < 4t/q whenever r²t ≤ u. Thus one comparison
covers the **closed** interval 1-kq/t ≤ r² ≤ u/t. Starting at a/b = 0,
each link checks bt ≤ kbq+at and moves to u/t. For the tail take
n = ceil(k/2), A = n(n+1) and use r³ μ_k ≤ A from the angular argument
in [INTERMEDIATE.md](INTERMEDIATE.md). The test
(A(b-a))² b < 16 k² a³ guarantees strict Pólya for r² ≥ a/b.

Window.chainSound proves this implication. Window.fortyOne checks the
16 links and the terminal inequality in Lean given 16 explicit F gaps.
In particular the second link covers 711/4811. The count gaps and
spectral inputs are still external.

Run `python3 research/eccentric-polya/chains.py`. It checks 16479 disk links
and seven polynomial strips for **every** k from 10 through 300.
The first line of chain_inputs.txt lists integers. Each later line gives
k and zero-based pairs of indices into the first line. A positive pair
is (t,u). A negative pair (-l,-h) uses the closed radius strip
[l/100000,h/100000]. Approximate eigenvalues proposed the disk pairs.
Only the integer replay is used for acceptance.

## Paying the seven remaining strips

The missing indices were 11,13,17,19,79 with respectively 1,2,1,2,1
strips. See strips.py for the exact endpoints. By reflection take d ≥ 0.
For each strip [L,H] split [0,1-L] into closed displacement intervals
[c-e,c+e]. The moving hole contains the disk of radius L-e at c and is
contained in the disk of radius H+e at c. On any polynomial use

    M_lower = unit mass - big disk mass
    E_upper = unit energy - small disk energy.

The big disk may protrude outside the unit disk. Its excess mass only
weakens the lower bound. The small disk is inside for every admissible
geometry in the cell. Hence 4k M_lower - (1-L²) E_upper is a lower
form for 4k M - (1-r²) E. This argument covers tangency limits
without assuming a positive lower bound for the clearance.

Use complex trials z^a conjugate(z)^b with a-b between -degree and
degree and min(a,b) equal to 0,1 (also 2 for 79). They are independent
on every open drum. Complexification preserves spectral multiplicities.
For rows (a,b),(c,d), mass is moment (a+d,b+c) and gradient energy is
2(ac+bd) times moment (a+d-1,b+c-1). Expanding about a real disk center
C, angular integration kills unequal powers. Moment (m,n) divided by π is

    sum_i binom(m,i) binom(n,i) C^(m+n-2i) R^(2i+2)/(i+1).

The checker clears denominators exactly. After scaling by 2^120, floor
each entry and subtract the matrix size from every diagonal. The error
is positive semidefinite by diagonal dominance, so this is a lower form.
Eliminate a nonzero diagonal pivot by congruence and count it only if
positive. Round the Schur complement down with the same diagonal
correction, valid for either pivot sign. Thus k+1 positive pivots give a
strict trial space. The seven strips take 27 displacement cells in total.

## Lean scope

schedule.py generates EccentricPolyaRows from the same archive.
Window.allRows checks by kernel reduction the full list, all adjacent
inequalities and all terminal tests. Row k is selected by index k-10.
Deleting the first link of row 10 fails the Boolean test. The panel
coordinates encode (1-r²)t ≤ w and r²t ≤ u. For a disk w=kq.
For a strip t=10^10, w=t-l², u=h². Window.through300 derives strict
Pólya from angular and cut inputs and the specified row's Pays facts.
Those disk counts and polynomial bounds are independently replayed
in Python. The integer computations and spectral interpretation have
not been proved in Lean. This finite result does not supply a uniform tail.

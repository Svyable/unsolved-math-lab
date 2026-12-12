# Two arithmetic restrictions from the Erdős variants matrix

Standalone Lean 4.33.1, importing only Init. Run `python3 audit.py`, `python3 replay.py`
and `python3 -O replay.py` in this directory. The audit treats warnings as errors,
checks the axiom report of every public theorem, and allows only propext,
Classical.choice and Quot.sound. The Python tests provide a separate finite check.

## 1148 · Boundary.lean

[Original question](https://www.erdosproblems.com/1148) ·
[earlier reduction](https://github.com/Svyable/erdos-1148/blob/950ca1a00bbd9548e789f4b77ae414e3581ab401/MainReduction.lean).
The new restriction requires one **positive** square to have base at least k−H,
where k² ≤ n < (k+1)². All three squares must still be ≤ n. The proofs here
were written independently. Priority of this restriction has not been established.

**Theorem** (`SquareBoundary.bridge`). Put r = n−k². Suppose 2H+2 ≤ k and
H²+H ≤ 2k. A representation fails to exist precisely when r ≡ 2 mod 4 and,
for every odd j between 1 and H, the number 2jk+r−j² is a prime times a positive
integer at most j. This allows H to grow. The hypotheses make the classification
uniform, without requiring H to be fixed as n changes.

**Why the cutoff appears.** At drop j the positive residual equals
(y−z)(y+z). For odd j in the hard class the box constraint is exactly that
the smaller factor exceeds j. If no such split exists, take the largest smaller
factor a. Above j³ the cofactor exceeds j². Splitting it again would give a
factor larger than j on one side and increase a on the other. Hence it is prime.

**Controls.** At k=14, r=10, j=5 the residual is exactly 125. No split fits,
yet no prime cofactor works. At n=262 the residuals 37 and 93 show the need for
three times a prime. At n=367 width three fails but width five succeeds via
14²+14²−5².

**Counting bridge.** For width three and 8 ≤ k ≤ K, the map
(u,v)=(2k+r−1,6k+r−9) identifies failures with the exact polygon and congruence
in `Polygon`, intersected with `PrimePair`. The latter requires u prime and
either v prime or v=3q with q prime. The inverse in `polygon_iff` is unique.
`bijection` records existence and uniqueness on the polygon side.

**Remaining analysis.** A Lean asymptotic would need prime counts in the two
scaled polygons with the mod-8 classes, then passage from complete square
blocks to arbitrary cutoffs. No asymptotic is asserted by these Lean files.

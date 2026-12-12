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

## 123 · Snug.lean

[Original question](https://www.erdosproblems.com/123) ·
[earlier antichain result](https://github.com/Svyable/erdos-123/tree/6bd1b8aa0acb27c2ecc3c45ddb2689f49fe1e0eb).
Consider sums of distinct positive integers of the form 2ᵃqᵇ with q odd and
q > 1. Write m for the minimum. Every term must be strictly less than 2m.
No primality assumption on q is used. The open three-base assertion is separate.

**Unique decoding.** Suppose D is a lower bound on every nontrivial power
of two congruent to 1 modulo q. If two sums agree and their minima m,n satisfy
2m ≤ Dn and 2n ≤ Dm, the lists are permutations of each other
(`Snug.simultaneous`). Take D=q+1 in general, D=16 for q=5.
In a strict window, at most one term belongs to a given q-exponent.
Reading modulo q recovers the entire first term or certifies it absent.
Cancel this term, divide by q and repeat. Both diameter bounds survive.
Allowing closed upper endpoints gives 2+3+4=3+6.

**Exact support** (`Snug.exact_band`). Let qᴸ < 2U ≤ qᴸ⁺¹. The set M of
admissible minima in [U,2U) has size L+1. Let E count the m in M satisfying
2m > qᴸ⁺¹. The number of distinct sums with these minima is exactly
(L+1+E)·2ᴸ. For each m the next column is available precisely at that strict
threshold. The per-minimum counts add by simultaneous uniqueness.

**Finite lower bound** (`Snug.many`). For any qᴸ < 2U there are at least
(L+1)·2ᴸ distinct positive sums at most 4U(L+1). Pick L+1 candidate minima
in [U,2U). At each minimum m, double each smaller candidate, keep the larger
ones and take any subset of these L alternatives. The separate bound on the
total matters because the exact support formula restricts only the minimum.

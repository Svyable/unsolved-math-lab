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

### Two-sided count by total at q = 3

Let R(X) count the positive integers at most X having a representation.
The Lean declaration `count_spec` spells out the nonempty list, distinctness,
two-base terms and strict ratio. Each represented integer counts once even
if other representations exist far outside its original band.

**Theorem** (`two_sided`, `all_cutoffs`). Write Xⱼ = 4·3ʲ·(j+1) and
Bⱼ = (j+1)·2ʲ. For every j ≥ 0,

    Bⱼ ≤ R(Xⱼ) ≤ 104 Bⱼ.

For every integer X ≥ 4 there is j with Xⱼ ≤ X < Xⱼ₊₁ and

    Bⱼ ≤ R(X) ≤ 416 Bⱼ.

**Upper bound.** Suppose U=3ʲ and U ≤ m < 3U. Every term x lies between U
and 6U, excluding 6U. Double it until it enters [4U,8U). Exactly j+2
possible values live there. No two terms of one representation coincide
after this operation, since their original ratio was strictly below two.

Given the resulting subset, mark the image z of m. Only z/4 and z/2
can be the minimum. Given m, divide each normalized value by four if
it reaches 4m, by two if it lies in [2m,4m), and otherwise keep it.
This recovers every original term. Thus if at most t terms are allowed,
it suffices to try the first t possible marks in each subset, in any fixed
order, with two readings per mark. The list covers every sum and has
length at most 2t·2ʲ⁺². Duplicates and inadmissible readings are harmless
in this direction. The proof does not assume globally unique representations.

For j < J take t = j+2. Their combined cost is bounded by 8(J+1)·2ᴶ.
For j ≥ J and total less than (b+1)·3ᴶ start at t = b and replace b
by ⌊b/3⌋ after each step. At most 24b·2ᴶ readings suffice, since the
next shell contributes at most two thirds of the previous budget. Put
b = 4(J+1). The lower bound is `many` at U = 3ᴶ and L = J.

**Real-variable corollary, on paper.** Put β = log(2)/log(3).
For Xⱼ ≤ X < Xⱼ₊₁ the ratio X/Xⱼ is bounded by 6, and log X is comparable
to j+1. Thus Xᵝ(log X)¹⁻ᵝ is comparable to 2ʲ(j+1) and

    R(X) = Θ(Xᵝ(log X)¹⁻ᵝ).

Only the conversion to real powers and logarithms remains outside Lean.
No leading constant, three-base density or global uniqueness is claimed.

### Replay scope

* 32,697 square-block inputs, 499,015 band checks and both polygon families
  through k = 180, with 1,154 distinct width-three failures.
* 1,310 minimum bands at odd bases 3, 5, 7, 9 and 15. The direct enumeration
  checks the exact size and the bounded-total lower bound independently.
* All 236,193 integer cutoffs from 4 through 236,196. The direct counts at
  X₀ through X₈ are 4, 20, 68, 193, 506, 1,248, 2,944, 6,813 and 15,498.
  The replay also checks the normalization and its inverse on the generated
  terms. These finite tests are separate from the proofs for all cutoffs.

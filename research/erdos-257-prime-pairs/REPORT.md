# Erdős 257 prime-pair Lambert claim — audit + Lean core

**Claim audited:** twinheterodox, Hexagon 2612.01288, *Every infinite
selection of prime pairs gives an irrational Lambert sum* (Dec 11, 2026,
14 pp., primarily AI-generated, human understanding "some parts",
unrefereed). Companion: Hexagon 2612.01273, *Linear independence of
Lambert sums for arbitrary disjoint sets of primes*.

**Theorem claimed:** for every integer `b ≥ 2` and every infinite set `E`
of unordered pairs of distinct primes,
`S_E(b) = Σ_{{p,q}∈E} 1/(b^{pq} − 1)` is irrational. No condition on
partner counts or reciprocal sum. At `b = 2` this is Erdős–Graham /
Erdős 257 restricted to exponents that are products of two distinct
primes. **Erdős 257 for unrestricted infinite `A` remains open**; nothing
here claims it.

## Verdict

**Written proof stands as far as this audit can check: no fatal gap
found.** Every load-bearing step was re-derived independently (below).
Status remains **CLAIM / unrefereed**, not PURE: no human referee, no
Lean proof of the theorem, provenance is Codex GPT-6.2-Astra with an
AI manuscript audit. The argument is, however, unusually checkable:
its only deep external input is Green–Tao (primes in arithmetic
progressions), used as a black box; everything else is elementary
counting, CRT, Ramsey, and a self-contained sieve/moment lemma.

This agrees with the contributor's Dec 11 audit claim ("no gap in
Theorem 1"), which we did not take on trust.

## Proof architecture (re-derived)

1. **Coefficient expansion.** `S_E(b) = Σ_y b^{-y} F(y)`, `F(y)` = selected
   edges with both endpoints dividing `y`. If rational, `L·S_E ∈ ℤ`
   gives integer tails `T(m)`. Deleting a prime `p ∥ y` removes exactly
   `G_p(y)` edges (neighbors of `p` dividing `y`).
2. **Inner signed array.** `s = 12^g` signed rows, `K = 4g` early depths:
   signs cancel on every early projection fiber, projections injective
   at retained depths `κ=K+1 … H=K^6`. Saving `s·2^{-K} = (12/16)^g`.
   Digit separation `0 < w−4 < 2w−2 < 4w−10 < 5w−8 < 6w−12` (`w ≥ 5`)
   verified; collision structure (slope `l+2` = sum of `l+1`, `l+4`,
   opposite parity) gives exactly 12 rows/block. Replay: `g=1,2` exact.
3. **First Green–Tao progression.** Primes `d_u = a + A·u` at the row
   indices; CRT forces `d_u ∥ x + h_{u,k}` exactly once and no other row
   prime in retained quotients. Early contribution reduces to neighbor
   counts `G_{d_u}` — deliberately not canceled.
4. **Outer array / compression.** `D = N^{Kℓ}` tests, `ℓ = 10K`. Digit
   pair `(z+R, j·a·z + A·z²)`: at early shift of matching type the
   projection reflects `z ↦ e − z`, so ≤ `3N/4` images per place;
   at retained shifts the difference factors as
   `(z−z')(h − j·a − A(z+z'))` with `A ∤ h − j·a`, hence injective.
   Early vectors therefore lie in a list with
   `log|list|/D ≤ K²(log b)·[12(3/4)^40]^g = o(1)`
   (`12(3/4)^40 < 1/1000`, Lean-checked). Random bits `ξ_i` then force
   mean distance-to-integer `M(n,ξ) ≥ 1/16` for **every** admissible `n`
   (union bound over the list; constant `2^{1/4}·3/4 < 1`).
5. **Signal prescription.** Each test's signal position gets
   `≈ b^κ/(2L)` induced edges iff `ξ_i = 1`, via CRT on large marks.
   Graph dichotomy: arbitrarily large bicliques ⇒ `O(√N₀)` marks,
   overshoot `O(√N₀)`; `K_{r,r}`-free ⇒ induced matching (finite degree)
   or Ramsey-independent leaves around a reserved infinite-degree center,
   with exceptional primes `B` (≥ `r` neighbors in the mark set) bounded
   by `(r−1)·C(|T|,r)` and excluded/sampled at the signals.
6. **Moment lemma (self-contained sieve).** A common sample in a
   progression where `E(1+Z_{l,k})² ≪ (k + log 2M)²` for the off-modulus
   prime-divisor counts at all `M = sD` rows simultaneously.
   Bonferroni truncation at `64Mj`, block reciprocal mass ≤ 4
   (from `Σ_{p≤m} ⌊m/p⌋ log p ≤ log m!`), transfer error `X^{-7/8}`
   vs survival `X^{-o(1)}`, sieved congruence bound `≪ 1/f + X^{-2/3}`.
   Checked line by line; constants are loose in the right direction.
7. **Contradiction.** Mean distance is `o(1)` as `X → ∞` then `g → ∞`
   (signal error, retained window `s·b^{-K}(K+P_K)²`, far tail
   `b^{-J}(log X)²` with `J = ⌈10 log log X⌉`), against the pointwise
   `≥ 1/16`. No `L` exists; `S_E(b)` irrational.

## Gaps / soft spots found (all minor, fixable)

- **Green–Tao consequence** is sketched, not proved: primes at prescribed
  indices of one progression, step a multiple of a fixed integer and
  arbitrarily large, terms beyond any cutoff. The subprogression argument
  given does work (choose spacing a large multiple, offset large, length
  larger still; coprimality of initial term and step from two distinct
  prime terms), but the manuscript compresses the bookkeeping.
- **Moment lemma edge cases:** `a_j = 64Mj` needs `j ≥ 1` (ensured by
  taking `C₀` large, unstated); the `μ_j ≤ 4Mj` block bound is stated
  via `Σ_{√z<p≤z} 1/p ≤ 4`, correct but the small-`z` end is not
  spelled out. Neither affects the estimate.
- **`V_i` sign:** outer digit second coordinates can be negative
  (`j·a·z + A·z²` for small negative `z` if `a` is large); the proof
  never needs `V_i ≥ 0`, only `U_i` distinct nonnegative. Harmless,
  unremarked.
- **List-size bookkeeping** records neighbor counts mod `b^K`; the
  coefficient is `−Lσ_u b^{-k}`, and shifting a count by `b^K` changes
  the contribution by the integer `L·b^{K−k}`. Correct, one line.
- Section 8 (block support vs Cook/Ringer criteria) was spot-checked:
  variance bound `Var f_F ≤ 5μ` and density conclusion are correct;
  the necessity-of-rare-divisor argument for Cook's criterion depends
  on the cited form of that criterion, not re-audited here.

No step was found that is false, circular, or silently assuming a
density/reciprocal-sum condition. In particular the two places such
proofs usually cheat — unknown neighbor counts and exceptional primes
with many mark-neighbors — are handled by compression (step 4) and the
`B`-exclusion (step 5) respectively, both sound.

## Companion 2612.01273

Linear independence of `1` and all `L_k(b)` for disjoint infinite prime
classes, no growth condition. Architecture is parallel (signed array,
pool-supply dichotomy, half-integer target, moment estimates) but it
**imports the author's earlier signed sparse Lambert theorem**
(Hexagon 2611.01392, also unrefereed) for the all-finite-reciprocal-sum
case, and the one-class theorem for context. So the companion's status
is one notch weaker: CLAIM resting on CLAIM. The main paper 2612.01288
is self-contained modulo Green–Tao. The mixed red-blue irrationality
would also follow from 2612.01288 directly (it is an infinite pair
selection), but full linear independence would not.

## Lean formalization (this PR)

`LambertCore.lean` — core-only Lean v4.35.0-rc2, no Mathlib, exit 0,
standard axioms (`propext`, `Classical.choice`, `Quot.sound`; the
compression numeric is axiom-free):

- `digitProj_reflect` — early-shift reflection identity (compression).
- `digitProj_diff` + `digitProj_injective_of_not_dvd` — retained-shift
  factorization and digit injectivity.
- `two_division` — abstract two-division identity.
- `inner_digits_strictMono` — inner-array retained digit separation.
- `saving_le` — `12^g ≤ 16^g`.
- `compression_factor` — `12000·3^40 < 4^40`, i.e. `12(3/4)^40 < 1/1000`.
- `bits_factor` — `2·3^4 < 4^4`.

`replay.py` — exact finite checks: inner array `g=1,2` (fiber sign sums,
retained injectivity, row count/distinctness), outer digit reflection
and image bound, two-division identity on 20,000 random graphs,
compression numerics. All pass.

**Not formalized:** Green–Tao input (not in Mathlib; the single biggest
blocker to a full Lean proof), the moment/sieve lemma, Ramsey/biclique
signal construction, CRT assembly, and the analytic limit argument.
A full formalization is a multi-thousand-line project gated on a
Green–Tao formalization or a substitute prime-progression input
(e.g. primes in AP at prescribed indices is exactly Green–Tao strength
for arbitrary index sets; Dirichlet alone does not give it).

## Labels

- 2612.01288: **CLAIM, proof audit-clean, unrefereed.** Strong subcase
  of Erdős 257; main problem open. Not submission-ready, no Palomar
  claim, novelty/priority not assessed beyond the manuscript's own
  comparison section.
- Lean core + replay: **PURE** for the finite/algebraic kernels stated.
- Companion 2612.01273: **CLAIM on CLAIM** (imports signed sparse
  theorem), not independently audited line-by-line here.

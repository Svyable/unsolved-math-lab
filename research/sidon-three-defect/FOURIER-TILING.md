# A Fourier tiling lemma for the end strips, and the middle-fill question

Status: **proved tradeoff lemma** (written proof below, numerically verified),
**not** a uniform bound on the three-defect bracket. The lemma constrains
the two end strips of a near-extremal Sidon set; the middle can in
principle repay the debt it creates, and that repayment is now the sharp
open step. No new Sidon bound is claimed here; no submission.

## 1. The lemma

Let `h ≥ 1` and let `L, R ⊆ [0, h]` be Sidon sets (all positive
differences distinct within each set) of the same size `m`, with
disjoint positive difference sets `Δ(L) ∩ Δ(R) = ∅`. Write
`E = h - |Δ(L) ∪ Δ(R)|` for the number of values in `[1, h]` realized
as a difference by neither set. Then

    E ≥ (2h+1)/(3π) - m + 1/2,
    |Δ(L) ∪ Δ(R)| ≤ (1 - 2/(3π))·h + m - 1/2 - 1/(3π).

In particular, when the strips are tight (`m² ≈ h`, so counting alone
gives `E ≈ h - m² ≈ 0`), the two difference sets together still miss a
positive fraction `2/(3π) ≈ 0.2122` of `[1, h]`. A single-set version
holds with the same proof: for one Sidon set `S ⊆ [0, h]` of size `m`,
`h - |Δ(S)| ≥ (2h+1)/(3π) - m/2 + 1/2`.

### Proof

Let `θ = 3π/(2h+1)` and `ζ = e^{iθ}`. For a finite set `S` write
`r_S(d)` for the number of ordered pairs in `S²` with difference `d`;
Sidon gives `r_S(d) ∈ {0, 1}` for `d ≠ 0`, and the disjointness
hypothesis gives `r_L(d) + r_R(d) ∈ {0, 1}`.

*Nonnegativity.* `0 ≤ |L(ζ)|² + |R(ζ)|²`, where `L(ζ) = Σ_{x∈L} ζ^x`.
In real form this is a sum of two squares:
`Σ_{x,y∈S} cos((x-y)θ) = (Σ_x cos xθ)² + (Σ_x sin xθ)² ≥ 0`.

*Fiber identity.* Expanding the squares,
`|L(ζ)|² + |R(ζ)|² = 2m + 2 Σ_{d=1}^h (r_L(d) + r_R(d)) cos(dθ)`.

*Missing values.* Put `s_d = r_L(d) + r_R(d) ∈ {0, 1}` and
`e_d = 1 - s_d ≥ 0`, so `E = Σ_d e_d`. Then
`Σ_d s_d cos(dθ) = Σ_d cos(dθ) - Σ_d e_d cos(dθ) ≤ Σ_d cos(dθ) + E`,
hence `0 ≤ 2m + 2 Σ_{d=1}^h cos(dθ) + 2E`, i.e.
`E ≥ -m - Σ_{d=1}^h cos(dθ)`.

*Dirichlet sum.* Telescoping,
`2 sin(θ/2) cos(dθ) = sin((d+1/2)θ) - sin((d-1/2)θ)`, gives
`2 sin(θ/2) Σ_{d=1}^h cos(dθ) = sin((h+1/2)θ) - sin(θ/2)`.
With `(h+1/2)θ = 3π/2`, the first sine is `-1`, so
`Σ_{d=1}^h cos(dθ) = -1/(2 sin(θ/2)) - 1/2`.
Since `0 < θ/2 < π` and `sin x ≤ x` for `x ≥ 0`,
`1/(2 sin(θ/2)) ≥ 1/θ = (2h+1)/(3π)`, hence
`Σ_{d=1}^h cos(dθ) ≤ -(2h+1)/(3π) - 1/2`, and the claim follows. ∎

### Sharpness of the constant

Numerically `min_θ Σ_{d=1}^h cos(dθ) ≈ -0.2174·h` (e.g. `h = 5000`),
while the explicit frequency `θ = 3π/(2h+1)` gives `-(2/(3π))h ≈
-0.2122·h`. So the constant `2/(3π)` is within 2.5% of the best
possible for any one-frequency argument of this form; no choice of
`θ` can push it past `≈ 0.2172`. A genuinely larger constant would
need a different kernel (several frequencies), not a better `θ`.

## 2. What it buys for the three-defect attack

Suppose `(A_N)` is a sequence of Sidon sets saturating the Umans bound,
`c_N → 2√2/3`. By `BOUNDARY-RENEWAL-INVERSE.md`, the end strips
`L_N, R_N` each contain `m = (1/√2 + o(1)) N^{1/4}` points in intervals
of width `h_N` with `(1/2 - o(1))√N ≤ h_N = o(N^{3/4})`. In the
tight-strip case `h_N = (1/2 + o(1))√N`, so `m² = (1 + o(1)) h_N`,
and the lemma applies with full force:

> `Δ(L_N) ∪ Δ(R_N)` misses at least `(2/(3π) - o(1))·h_N` values in
> `[1, h_N]` — about 21% of the short distances in the strip range are
> not realized inside the ends at all.

**Filling debt.** For the defect `D` to be small, those missed values
must be realized by pairs of `A_N` with at least one endpoint outside
`L_N ∪ R_N` (see §3 for why `D`-small forces almost all short
differences to be present). The middle — second strips plus bulk —
must therefore supply at least `(2/(3π) - o(1))·h_N` distinct short
differences that the ends cannot supply. That is the tradeoff the
lemma proves: endpoint concentration at saturation is paid for by a
forced short-difference debt elsewhere.

A generalized form is worth recording: for any `J` Sidon sets
`S_1, …, S_J ⊆ [0, h]` with pairwise disjoint difference sets,
`h - Σ_j |Δ(S_j)| ≥ (2h+1)/(3π) - (Σ_j |S_j|)/2 + 1/2`. It is only
nontrivial when the total size `T = Σ_j |S_j|` satisfies `T ≲ √h` —
exactly the end-strip regime. For the whole middle (`T ≈ √N`,
`h = h_N`) it is vacuous, which is the precise sense in which the
lemma extracts everything the ends can give and nothing about the
middle.

## 3. Why `D`-small forces short-difference completeness

This is quantitative, for the actual `m = 128` Hou–Zhao certificate
(`research/hou-zhao-optimize/cert_stage4_m128_L6_R8.json`, `γ =
0.942837379248193`). Its averaged autocorrelation `C(d)` satisfies
`C(d)/C(0) ≥ 0.326` for `d ≤ H/2` (computed exactly from the
certificate rationals; `C(0) = a/H` with `a ≈ 1.3225`), so each
missing difference `d ≤ H/2` contributes at least `0.431/H` to `D`.
Hence

    #{d ≤ H/2 : d ∉ Δ(A)} ≤ 2.32 · D · H.

If the bracket is `≤ η`, then `D ≤ η·N^{-1/4}` and the missing count
in `[1, H/2]` is `≤ 2.32·η·N^{1/2}`. At the target `η ≈ 2.8·10⁻⁵`
(the gap `γ - 2√2/3` for this certificate) that is `≲ 6.5·10⁻⁵·√N`
missing short differences — against `H/2 ≈ N^{3/4}/2` available
slots. So a near-extremal set must realize short differences almost
completely, and the ends' `≈ 0.21·h_N` missed values in `[1, h_N]`
genuinely have to be repaid by the middle: they are a large multiple
of the total missing allowance.

## 4. The obstruction: the middle can repay — and what the companion result adds

The lemma does **not** give a uniform lower bound `η` on the bracket,
for a precise reason. The debt can in principle be repaid: the middle
has `≈ √N` points and `≈ N/2` pairs, and a uniform middle supplies
`≈ h_N` pairs with difference `≤ h_N` — numerically enough to cover
the ends' gaps. This is not just a counting possibility:

* `ENDPOINT-REALIZABILITY.md` (commit `8563c26`, read firsthand):
  the two limiting renewal endpoint profiles **can** coexist in a
  genuine Sidon set. The construction is sparse (`O(N^{5/16})`
  points, not `√N`), so it falsifies the claim that endpoint shape
  alone — profiles plus difference uniqueness within and between the
  end clusters — forces a contradiction. Any contradiction must
  enforce bulk size and occupancy, joint short-difference saturation,
  or finer endpoint-scale control.
* The only tight scale in the problem is the end strips
  (`m² ≈ h_N`). The middle has no tight scale: a window of length
  `h_N` holds `≈ N^{1/4}` middle points with `≈ √N/2` internal
  differences, far below `h_N`, so the Fourier lemma applied
  window-by-window is vacuous there. The interval bound
  (`|A ∩ I| ≤ √(2|I|) + 1`) is likewise too weak: it caps the middle's
  pairs with difference `≤ H` at `≈ N^{7/8}`, far above the `≈ H`
  needed.

The companion note `BULK-CLUSTER-BUDGET.md` (commits `3f0cb23`,
`e3c1f8a`, same branch) proves the global form of the same
obstruction and sharpens it: for disjoint clusters `E_i` of diameter
`o(N^{3/4})` with `|E_i|/N^{1/4} → α_i`, `Σ_i α_i² ≤ 1` — the two
endpoint clusters (`α_i = 1/√2`) already saturate the budget, so no
third cluster of size `≈ N^{1/4}` can exist. At saturation, apart
from `o(√N)` holes every distance `≤ h/2` is either cluster-internal
or realized by a middle pair. The Fourier lemma quantifies the
end-strip side of that statement: the ends on their own miss a
positive fraction (`≈ 21%`) of `[1, h_N]`, so the middle's filling
duty is not `o(√N)` in the strip range — it is `≈ 0.1·√N` specific
gap values there, on top of its own complement, at every admissible
scale. The budget theorem gives no stricter coefficient by itself,
and neither does the Fourier lemma: both point at the same next
question, stated in the budget note as whether near-saturation
forces an unavoidable loss in the middle **across several window
widths**, even with no single additional cluster present.

The companion note `ONE-ENDPOINT-FOREST.md` (commit `56de78d`,
same branch) solves the exact one-endpoint completion problem:
completing a Sidon pool against a single fixed endpoint is a forest
matching problem, and the ternary (Schur) constraints can force the
loss of a linear fraction of an already Sidon pool even when every
two-point extension is legal (sharp retention `2/3` without doubling
pairs, `1/2` with). It does not settle two endpoint clusters or the
asymptotic bound, and it makes the middle-fill question sharper
rather than easier: with two endpoint seeds the individual Schur
forests interact, and the actionable next test is to measure and
bound those interacting forests for the actual renewal-profile
endpoint seeds against near-full interval pools.

So the sharp open step is now the **middle-fill question**: can the
middle simultaneously (i) reach `≈ √N` points, (ii) realize `[1, H]`
up to `O(N^{1/2})` missing differences while avoiding the ends'
spent values, (iii) keep all its differences distinct from each other
and from the cross differences, and (iv) keep the endpoint profile?
The next concrete targets, in order:

1. **Second-strip forcing / multi-scale cascade.** The debt's
   cheapest repayment is local: pairs `L_N × S_L` and inside the
   second strip `S_L = A ∩ (h_N, 2h_N]`. Quantify it: either
   `|S_L| ≥ c·m` for some explicit `c > 0`, or the middle-middle
   pairs realize `≥ c·h_N` values of the gap set. Then iterate the
   Fourier lemma at scale `2h_N` on `L_N ∪ S_L` and track the
   accumulated debt across scales `2^j h_N` up to `H` — i.e. test
   the budget note's multi-window-loss question with the Fourier
   lemma as the per-scale input. The missing ingredient for
   closing this cascade is a bound on middle-middle pairs'
   contribution to `[1, h_N]` specifically.
2. **Windowed Fourier lemma.** Apply the single-set lemma to the
   middle restricted to windows, conditioned on the renewal
   profile's small-`t` behaviour (`U(t)` for `t → 0`), which is
   currently unknown. Either the profile forces a tight window
   somewhere in the bulk (and the lemma bites there), or the profile
   itself must be refined.
3. **Exact small cases as a guide.** The exhaustive checks show the
   lemma is loosest exactly at the perfect Golomb ruler
   `(0, 1, 4, 6)` (single-set slack `0.12` at `h = 6`); the extremal
   small cases for the two-set lemma are the degenerate ones. A
   computational search for Sidon sets maximizing short-difference
   coverage at moderate `N` (Singer vs. greedy vs. optimized) would
   show how close the middle can actually come to repaying the debt.

## 5. Verification record

* `python3 ledger.py` re-run: **926 exact checks** pass (identity +
  signs, Sidon subsets of `[0, 11]`, two kernel/weight systems).
* `SidonDefect.lean` rebuilt firsthand (`lake env lean`, Lean
  `v4.35.0-rc2` toolchain in `erdos-cook/hou-zhao-attack`):
  `'SidonDefect.three_defects' depends on axioms: [propext, Quot.sound]`,
  exit 0.
* Fourier lemma numerics (`fourier_ledger.py`, exact integer
  arithmetic except the Dirichlet scan):
  - Dirichlet scan: `min_θ Σ_{d=1}^h cos(dθ)/h = -0.2295, -0.2233,
    -0.2185, -0.2178, -0.2174` for `h = 50, 100, 500, 1000, 5000`;
    explicit `θ = 3π/(2h+1)` attains `-0.2122·h` throughout.
  - Two-set exhaustive, `h ≤ 15`, near-tight regime: **14,914**
    disjoint-difference Sidon pairs, min slack `E - bound = 0.9695`
    (attained at the degenerate `h = 2, m = 2` case).
  - Single-set exhaustive, `h ≤ 12`: **2,030** Sidon sets, min slack
    `0.1207` at the perfect Golomb ruler `(0, 1, 4, 6)`, `h = 6`.
  - Singer perfect difference sets (verified cyclically and as
    integer Sidon sets): `p = 2` (`m = 3, h = 3, E = 0`),
    `p = 3` (`m = 4, h = 6, E = 0`), `p = 5` (`{0,1,4,10,12,17}`,
    `m = 6, h = 17, E = 2`), `p = 7` (`{0,1,3,13,32,36,43,52}`,
    `m = 8, h = 52, E = 24`); all satisfy the single-set bound.
  - Random disjoint-difference pairs (greedy, verified Sidon +
    disjoint): `h = 100, 500, 1000, 5000` with slacks `30.67,
    200.29, 463.19, 2729.36`.
  - During this work two buggy checks were caught and fixed before
    reporting: a greedy constructor that could accept midpoint
    collisions (producing non-Sidon sets) and a modular-difference
    search whose backtracking dropped internally-colliding new
    differences. All numbers above are from the corrected runs.
* Umans bound, verified firsthand from Tao's optimization catalog
  (`teorth.github.io/optimizationproblems/constants/5a.html`, live
  Dec 9/10): best upper bound `C_{5a} ≤ 2√2/3 ≈ 0.9428090416`
  [Uma26], explicit `F(N) ≤ N^{1/2} + (2√2/3) N^{1/4} + 4/9` for
  `N ≥ 10⁷`, formally proved end to end in Lean 4.36.0 / Mathlib
  without finite certificates or unrefereed external lemmas
  (finite-sidon-upper-bound, commit `d0fed5e`), registered as
  Palomar `PALOMAR-2026-12-05-000029` v1. Best lower bound `0` —
  so `2√2/3` is an upper bound on the Sidon constant, **not** a
  lower bound on what methods can achieve, and its sharpness is
  open (no known construction has `c_N → 2√2/3`). The Palomar
  registry page itself is JS-rendered and returned no readable text
  to a text fetch; the entry is recorded here from the catalog's
  explicit citation. The catalog also records the symmetric
  Hou–Zhao certificate `0.942809048611` [Nutz26], superseded by
  Uma26's exact `2√2/3`.
* Lean formalization of the Fourier lemma: `FourierTiling.lean`
  — see the file header for its build status. The written proof
  above and the numeric ledger are the verification for this PR;
  the Lean file is in progress, not a claimed certification.

## 6. What is not claimed

No uniform lower bound `η > γ - 2√2/3` on the bracket is proved,
no new Sidon constant is claimed, and nothing here is
submission-ready. The Fourier lemma is a proved, uniform tradeoff
for the end strips; the step from it to a bound on `D` itself is
exactly the middle-fill question in §4.

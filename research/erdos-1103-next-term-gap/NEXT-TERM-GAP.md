# Erdős #1103: how soon must the next legal term appear?

Status labels used here: **Lean-checked** (compiled locally, standard axioms only), **computed**
(exact integer computation, reproducible from the files in this folder), **written** (a proof on
paper, self-checked, not refereed, not formalised), **heuristic**, **conjectural**.

Nothing here solves #1103. The growth question stays open: the known bounds are
`j^{15/11-o(1)} ≪ a_j` (Konyagin, as cited on the problem page) and published constructions
with `a_j ≤ exp(C j / log j)` (van Doorn–Tao).

## 0. Frozen statement and sources (accessed 2026-12-07, America/Chicago)

**Problem ([erdosproblems.com/1103](https://www.erdosproblems.com/1103), status: open; page last edited 3 Dec 2025).**
Let `A` be an infinite sequence of integers such that every `n ∈ A + A` is squarefree. How fast must `A` grow?
(Source [Er81h, p. 180]. Erdős notes a sequence with exponential growth exists and does not expect one of polynomial growth.)

Verified background:

* W. van Doorn, T. Tao, *Growth rates of sequences governed by the squarefree properties of its translates*,
  [arXiv:2512.01087](https://arxiv.org/abs/2512.01087) (submitted 2025-11-30). In v1: Theorem 8, `a_j ≫ j^{4/3}`
  (problem page: `a_j > 0.24 j^{4/3}`); Theorem 7, a sequence with squarefree sums and `a_j ≤ exp(C j/log j)`
  (§4.3, with `C` any constant `> 4` for large `j` per §4.4). Their method: put every new term in the class `1 mod W_j`,
  `W_j = ∏_{p ≤ (1/10) log x_j} p²`, and take a union bound over larger primes.
* Konyagin (Izv. Math. 2004), as cited on the problem page and in T. Tao's 2 Dec 2025 comment there:
  `a_j ≫ j^{15/11 - o(1)}`, and finite sets in `[1, N]` of size `≫ log² N · log log N`. Tao remarks that pasting
  these together *would* give `a_j ≪ exp(O(j^{1/2}/log^{1/2} j))`, "but we have not checked whether such a pasting is possible".
  I have not read Konyagin's paper; these are second-hand citations.
* An unrefereed proof claim on the problem page (Xiyu Hu, "using GPT-5.6 Sol", 2026-07-23) asserts a set with squarefree
  sums and `a_j ≤ exp(C√j)` via a Konyagin-style quadratic Brun sieve. Not checked here.
* Formalisation: the problem page says "Formalised statement? No". google-deepmind/formal-conjectures has **open, unmerged**
  [PR #8421](https://github.com/google-deepmind/formal-conjectures/pull/8421) (`FormalConjectures/ErdosProblems/1103.lean`,
  statements `erdos_1103`, `variants.lower`, `variants.upper`, `variants.mod_sq`); an earlier PR #5929 was closed. Read only.
* "Its asymptotic density" (the user's phrase) refers to the **legal-extension density** in
  [Svyable/eponym `erdos/squarefree-extension-pressure.md`](https://github.com/Svyable/eponym/blob/main/erdos/squarefree-extension-pressure.md)
  (written, no Lean, no novelty claim): for a finite seed `A` with squarefree sums,
  `δ(A) = (1/4) ∏_{p odd} (1 − (1 + r_p(A))/p²)`, `r_p(A) = |A mod p²|`, is the natural density of legal one-point extensions,
  and over seeds of size `k` its minimum is `δ_k` with `−log δ_k ∼ 4 log(1+√2) · √k / log k` (`4 log(1+√2) ≈ 3.5255`).
  That note says explicitly that it gives no bound on the first legal extension. This folder is about exactly that gap.

## 1. Definitions

* A finite or infinite `A ⊂ ℕ` has **squarefree sums** if `a + a'` is squarefree for all `a, a' ∈ A` (including `a = a'`).
* For a finite nonempty `A` with squarefree sums, `x` is a **legal term after A** if `x > max A` and `A ∪ {x}` has squarefree sums,
  i.e. `2x` and every `x + a` (`a ∈ A`) are squarefree.
* The **greedy sequence**: `a_1 = 1`, `a_{k+1}` = least legal term after `{a_1, …, a_k}`. First terms
  `1, 5, 21, 37, 41, 65, 73, 101, 137, 165, 181, 217, 281, …` (computed; no OEIS match for the first ten terms on 2026-12-07).
* **Gap question.** Bound `L(A) − max A`, where `L(A)` is the least legal term after `A`, in terms of `k = |A|` and `M = max A`.

What density does and does not give. `δ(A) > 0` says legal terms have positive density, so `L(A)` exists. It says nothing
about where the first one is: the large primes `p ≈ √M` each kill up to `k+1` integers of any short window and there are
about `√M / log M` of them, and the small-prime pattern has period `W = 4∏ p²`, far longer than `1/δ(A)`.
A gap bound is therefore a short-interval sieve statement, not a density statement.

Why gaps are the right currency. If `L(A) − max A ≤ E(k)(1 + √M)` with `E(k) ≥ 1` nondecreasing, then the greedy sequence obeys
`√a_{n} ≤ 1 + Σ_{j<n} E(j)` (Lean-checked: `sqrt_le_of_steps`), so `a_n ≤ (1 + n E(n))²`. Any additive `M^θ` with `θ < 1`
in place of `√M` is equally harmless. So per-step gap bounds translate directly into growth bounds.

## 2. Ladder of gap bounds

| level | gap bound for a `k`-seed | growth it gives | status |
|---|---|---|---|
| union bound + CRT (van Doorn–Tao §4.3 method) | `exp(O(k/log k))` | `a_n ≤ exp(O(n/log n))` | published (arXiv) |
| **Theorem G** (this folder): CRT for `p ≤ √(2k+2)`, pure Brun sieve for `√(2k+2) < p ≤ 4k+4`, union bound above | `exp(O(√k)) · (1 + √M)` | greedy: `a_n ≤ exp(O(√n))` | **written** (support lemmas Lean-checked) |
| **Lemma S** (target) | `δ(A)^{-κ} · exp(o(√k/log k)) · (1 + M^θ)`, fixed `κ`, `θ < 1` | `a_n ≤ exp(O(√n / log n))` | **conjectural**; strong numerical support (§5) |

Theorem G's growth order `exp(O(√n))` matches the unrefereed Hu claim and is weaker than Tao's pasting heuristic
`exp(O(√(n/log n)))`. No novelty is claimed. What it adds is that (i) it is a bound on the **next term**, uniform over all
seeds, and (ii) it applies to the **greedy sequence itself**, with an elementary, self-contained proof.

## 3. Theorem G (written)

**Theorem G.** There is an absolute constant `C` such that for every finite nonempty `A ⊂ ℕ` with squarefree sums,
`|A| = k`, `max A = M`, there is a legal term `x` with `M < x ≤ M + e^{C√k}(1 + √M)`.

**Corollary G′ (greedy growth).** The greedy sequence satisfies `a_n ≤ exp(C′√n)` for all `n ≥ 2`.

### Proof (Lamport hierarchy)

Fix `A`, `k`, `M`. For an odd prime `p` let `F_p = {0} ∪ {−a mod p² : a ∈ A}`, `f_p = |F_p| ≤ k + 1`, `g_p = f_p / p²`. At 2 set `F_2 = {0, 2} ∪ {−a mod 4 : a ∈ A}`.
An integer `x > M` is legal iff `x mod p² ∉ F_p` for every prime `p` (the conditions `p² ∤ 2x` and `p² ∤ x + a`). The size bound `f_p ≤ k + 1` is used only at odd primes.

Parameters: `z = ⌈√(2k+2)⌉`, `w = 4(k+1)`, `P₂ = {primes z < p ≤ w}`, `P₃ = {primes p > w}`,
`W = 4 ∏_{3 ≤ p ≤ z} p²`, `λ = Σ_{p∈P₂} g_p`, `Π = ∏_{p∈P₂}(1 − g_p)`, `m` = least odd integer `≥ e²λ + 3`,
`Φ = Σ_{p∈P₂} f_p`, `R = Σ_{j=0}^{m+1} Φ^j / j!`, `σ_w = Σ_{p > w} p^{-2}`.

**⟨1⟩1. Small primes by CRT.** There is `b mod W` such that every `x ≡ b (mod W)` passes the test at every prime `p ≤ z`.
* ⟨2⟩1. Every `a ∈ A` is odd and all elements of `A` agree mod 4. *(Lean-checked: `odd_of_squarefree_two_mul`, `mod_four_eq`.)*
  Take `b ≡ a₁ (mod 4)`; then `2x ≡ 2 (mod 4)` and `x + a ≡ 2a₁ ≡ 2 (mod 4)`.
* ⟨2⟩2. For each odd `p ≤ z` there is a class mod `p²` outside `F_p`, because `2 r_p(A) + 1 ≤ p²` gives
  `f_p ≤ 1 + r_p(A) < p²`. *(Lean-checked: `two_mul_card_residues_lt`, `exists_free_class`.)*
* ⟨2⟩3. Combine the classes by CRT (moduli pairwise coprime). ∎

**⟨1⟩2. Interval counts.** Let `I = (M, M + H]` with `H` a positive integer, and `Q ⊆ P₂` with `d = ∏_{p∈Q} p`.
The `x ∈ I` with `x ≡ b (mod W)` and `x mod p² ∈ F_p` for all `p ∈ Q` number `(H/W)∏_{p∈Q} g_p + θ_Q ∏_{p∈Q} f_p`,
with `|θ_Q| ≤ 1`. Each choice of classes is one class mod `W d²` (CRT), and it meets `I` in `H/(W d²) + θ` points, `|θ| ≤ 1`.
The same holds with an extra fixed condition `x ≡ c (mod p₀²)`, `p₀ ∈ P₃`, after replacing `W` by `W p₀²`.

**⟨1⟩3. Sieve for `P₂` (Bonferroni).** Let `S` be the number of `x ∈ I`, `x ≡ b (W)`, that pass every `p ∈ P₂`. Then
`S ≥ (H/W)(Π − e_{m+1}(g)) − R`.
* ⟨2⟩1. For `m` odd, inclusion–exclusion truncated after `j = m` gives a lower bound for the count of elements with none of the
  properties (Bonferroni inequalities). Insert ⟨1⟩2: `S ≥ (H/W) B_m(g) − Σ_{j ≤ m} e_j(f)`, with `B_m(g) = Σ_{j≤m} (−1)^j e_j(g)`.
* ⟨2⟩2. Applied to independent events of probabilities `g_p`, the Bonferroni inequalities give `B_m(g) ≤ Π ≤ B_{m+1}(g)`, so
  `B_m(g) ≥ Π − e_{m+1}(g)`. Also `Σ_{j≤m} e_j(f) ≤ Σ_{j≤m} Φ^j/j! ≤ R`. ∎

**⟨1⟩4. Tail primes `P₃`.** Let `T` count the `x` from ⟨1⟩3 that fail at some `p ∈ P₃`. Then
`T ≤ (k+1)[(H/W) σ_w (Π + e_{m+2}(g)) + √H · R] + (k+1) π(√(2(M+H)))`.
* ⟨2⟩1. A failure at `p` means `p² | x + a` or `p² | 2x`, so `p² ≤ 2(M+H)`.
* ⟨2⟩2. If `W p² > H`, each of the `f_p ≤ k+1` classes meets the progression in `I` at most once. That contributes at most
  `(k+1) π(√(2(M+H)))`.
* ⟨2⟩3. If `W p² ≤ H` (at most `√H` such primes), use the even truncation `m+1` (an upper bound) inside `x ≡ c (mod p²)`:
  each class contributes `≤ (H/(W p²))(Π + e_{m+2}(g)) + R`. Sum over the classes and primes. ∎

**⟨1⟩5. Choice of parameters.**
* ⟨2⟩1. `(k+1) σ_w ≤ 1/4`, since `σ_w < Σ_{n > w} n^{-2} < 1/w`.
* ⟨2⟩2. For `p > z` we have `p² > 2k+2`, so `g_p < 1/2`, and `1 − t ≥ e^{-2t}` on `[0, 1/2]` gives `Π ≥ e^{-2λ}`.
* ⟨2⟩3. `e_j(g) ≤ λ^j/j! ≤ (eλ/j)^j ≤ e^{-j}` for `j ≥ e²λ`, so `e_{m+1}, e_{m+2} ≤ e^{-e²λ-4} ≤ Π/8`.
* ⟨2⟩4. Hence `(H/W)[Π − e_{m+1} − (k+1)σ_w(Π + e_{m+2})] ≥ (H/W)·Π·(1 − 1/8 − 9/32) > (H/W) Π / 2`. ∎

**⟨1⟩6. Positivity.** The number of legal `x` in `I` is at least `S − T`. By ⟨1⟩3–⟨1⟩5, with `π(y) ≤ y` and `R ≥ 1`, this exceeds
`HΠ/(2W) − 3(k+1)R√H − 1.5(k+1)√M`. Both subtracted terms are at most `HΠ/(4W)` once
`H ≥ E₁ + E₂√M`, where `E₁ = (12(k+1)RW/Π)² + 1` and `E₂ = 6(k+1)W/Π`. So a legal term exists in `(M, M + ⌈E₁ + E₂√M⌉]`. ∎

**⟨1⟩7. Size of `E₁, E₂`.**
* ⟨2⟩1. `W ≤ ∏_{p ≤ z} p² ≤ 16^z = e^{O(√k)}`, using `n# ≤ 4^n` (Mathlib `primorial_le_four_pow`).
* ⟨2⟩2. Rosser–Schoenfeld (Illinois J. Math. 6 (1962), Theorem 1) give `π(t) < (t/log t)(1 + 3/(2 log t))` for `t > 1`,
  so `π(t) ≤ 3.17 t/log t` for `t ≥ 2`. Partial summation then gives `Σ_{p>z} p^{-2} ≤ 6.34/(z log z)`, hence
  `λ ≤ (k+1)·6.34/(z log z) = O(√k / log k)` and `m = O(√k/log k)`.
* ⟨2⟩3. `Φ ≤ (k+1)(4k+4)`, so `log R ≤ log(m+2) + (m+1) log Φ = O(√k/log k) · O(log k) = O(√k)`.
* ⟨2⟩4. Hence `log E₁, log E₂ = O(√k)` (also `O(1)` for bounded `k`), proving Theorem G.
  `theorem_g_constants.py` evaluates `log E₁/√k` numerically: about 22–33 for `1 ≤ k ≤ 10⁶`. ∎

**Proof of G′.** Put `E(n) = ⌈E₁(n) + E₂(n)⌉ + 1`. Then `a_{n+1} ≤ a_n + E(n)(1 + √a_n)`, and `sqrt_le_of_steps`
(Lean-checked) gives `√a_n ≤ 1 + Σ_{j<n} E(j) ≤ 1 + n e^{C√n}`. ∎

Self-audit notes (forward and reverse):
* Forward: ⟨1⟩1 uses only `A`'s own squarefree sums, so the seed need not be greedy. The step ⟨1⟩2 → ⟨1⟩3 needs the classes
  inside each `F_p` to be distinct residues (true: `F_p` is a set), so the count for `Q` is a sum over disjoint classes.
  ⟨1⟩4 uses truncation `m+1`, which is even, so it is an upper bound. ✓
* Reverse: the conclusion needs `S − T > 0`, which ⟨1⟩6 supplies. ⟨1⟩6 needs ⟨1⟩5.4, which needs `(k+1)σ_w ≤ 1/4`
  (⟨2⟩1) and the two `e_j` bounds (⟨2⟩3). Those need `g_p < 1/2` on `P₂`, which comes from the choice of `z`. ✓
* The only external inputs are the Bonferroni inequalities, CRT, Rosser–Schoenfeld Theorem 1, and `n# ≤ 4^n`.
* Not Lean-checked: ⟨1⟩2–⟨1⟩7. Formalising Bonferroni over `Finset.powerset` is the main cost.

## 4. The lemma that would change the outcome

There are **two** bottlenecks in the displayed proof: the CRT modulus `W` and the absolute Bonferroni error budget `R`. Each is `exp(Θ(√k))` in the worst case, even though the small-prime density loss is only `exp(O(√k/log k))`. See the [referee note](REFEREE-GAP.md) for a seed construction, a lower bound on `R`, and the window-count strengthening of Theorem G.

**Lemma S (conjectural).** There are `κ ≥ 1` and `θ < 1` such that for every finite `A` with squarefree sums, `|A| = k`,
`max A = M`: `L(A) − M ≤ δ(A)^{-κ} · e^{o(√k/log k)} · (1 + M^θ)`.

Lemma S with any fixed `κ` would give `a_n ≤ exp(O(√n/log n))` for the greedy sequence, because `δ(A) ≥ δ_k` for every
admissible `k`-set and `−log δ_k = O(√k/log k)`. That beats the Hu claim's order and Tao's pasting heuristic. For a bound with `0 ≤ θ < 1`, the recurrence alone gives an upper leading constant at most `κ·4 log(1+√2)/(1−θ)` in `log a_n` on this scale, not the bare density constant unless `θ = 0`. The greedy data are only heuristic (§5). It still would not decide Erdős's
polynomial-growth question; that needs a matching lower bound.

What Lemma S reduces to. With CRT for `p ≤ √(2k)` replaced by sieving, the small-prime part is a **Jacobsthal-type** question
for a dense product sieve. If `S_z(A) = {x ≡ a₁ (4) : x mod p² ∉ F_p for odd p ≤ z}` has density `d_z` and maximal gap `G_z`,
a candidate input is `G_z ≤ d_z^{-κ} z^{O(1)}` at `z ≈ √(2k)`, uniformly in `A`. That would control the small-prime stage, but would not by itself control the Bonferroni remainders or counts after conditioning on a larger prime square. A separate compatibility bound is still needed. For one excluded class per prime, Jacobsthal gaps exceed the reciprocal density only by polynomial factors in `z`,
and that is the analogy behind the conjecture. Here about half the classes at each `p²` are excluded, so it is a high-dimensional
sieve, and I know of no bound in this regime. I have not proved it.

## 5. Computations (computed)

All integer computations are exact. Floating point appears only in the normalisation `gap · δ(A_k)`.

* `greedy.c`: the greedy sequence through `4·10⁹` has **1543 terms**, with `a_1543 = 3 986 635 501`
  (output SHA-256 `6b46a743…fb4c`). An independent Python trial-division check reproduces the first 208 terms.
* `gap_stats.py` (normalised gaps `g_k δ(A_k)`, `g_k = a_{k+1} − a_k`): over `k ≤ 1542` the mean is **1.022**, the median
  **0.721**, and the maximum **6.85** (at `k = 1028`). The tail frequencies `P(gap·δ > t)` for `t = 1, 2, 3` are
  0.3675 / 0.1338 / 0.0541, against `e^{-t}` = 0.3679 / 0.1353 / 0.0498. At `t = 4, 5` the observed tail is a little heavier
  (0.0236 vs 0.0183; 0.0111 vs 0.0067). So **next-term gaps behave like Exp(1)/δ(A_k)**: Lemma S with `κ = 1` and polylog
  losses fits the data.
* Greedy saturates small primes: `r_p(A_1543) = (p²−1)/2` for every `p ≤ 31`. Its `−log δ(A_k)` tracks the minimum
  `−log δ_k` within about 1.3 at `k = 1500` (16.54 vs 17.83).
* Growth: `c_eff = log a_k / (√k / log k)` falls slowly, from 4.60 at `k = 100` to 4.14 at `k = 1500`, consistent with
  `a_k = exp((c+o(1))√k/log k)` and `c` near 3.5.
* `smallprime_gap.c`: exact maximal gaps of `S_z(A_1543)` over a full period:

| z | period W | #S_z per period | max gap G_z | W/#S (mean gap) | G_z / mean | log G_z / log(mean) |
|---|---|---|---|---|---|---|
| 3 | 36 | 4 | 16 | 9.00 | 1.78 | 1.26 |
| 5 | 900 | 48 | 64 | 18.75 | 3.41 | 1.42 |
| 7 | 44 100 | 1 152 | 240 | 38.28 | 6.27 | 1.50 |
| 11 | 5 336 100 | 69 120 | 916 | 77.20 | 11.87 | 1.57 |
| 13 | 901 800 900 | 5 806 080 | 2 704 | 155.32 | 17.41 | 1.57 |
| 17 | 260 620 460 100 | 836 075 520 | 6 092 | 311.72 | 19.54 | 1.52 |

  The worst small-prime gap exceeds the mean gap by a growing factor, but that factor's growth slows (about ×1.9 per prime up to
  `z = 11`, then ×1.47 and ×1.12). The exponent `log G_z / log(1/d_z)` peaks at 1.57 and drops to 1.52 at `z = 17`. That is
  consistent with a finite `κ` in Lemma S (heuristic; tiny `z`, one residue pattern). The `z = 17` run took 11.5 minutes.

## 6. Gap register

1. **Lemma S** (open): the Jacobsthal-type bound for the dense small-prime sieve, uniform over admissible residue patterns.
2. Lean: Bonferroni over `Finset.powerset` and the CRT interval count (⟨1⟩2–⟨1⟩4) are not formalised. ⟨1⟩7 needs an explicit
   Chebyshev bound in Lean (PrimeNumberTheoremAnd or Mathlib may have one; not checked).
3. Is Theorem G already in the literature (Konyagin 2004; the Hu claim) in some form? A literature check is needed before any
   external use. **No novelty claim.**
4. A lower-bound counterpart for the greedy sequence (`a_n ≥ exp(c√n/log n)`) would need greedy to saturate the small primes
   provably and an upper-bound sieve in long intervals. Open; not attempted.

# Erdős #1103: why pasting stalls at exp(√j), and the one lemma that beats Tao's heuristic

Labels: **Lean-checked** (local build, Lean v4.36.0 / Mathlib `fc4f59e577`, standard axioms only, no `sorry`),
**computed** (exact integers), **written**, **heuristic**, **conditional**, **conjectural**.
Nothing here solves #1103, and no novelty is claimed. Sources are listed in `NEXT-TERM-GAP.md` §0.

**Background, assumed and flagged as conditional wherever it is used.** The bound `a_j ≤ exp(C√j)`:
*Hu (unrefereed, erdosproblems.com/1103)*, and our written Theorem G (`NEXT-TERM-GAP.md` §3), which bounds the next term within
`e^{C√k}(1+√M)` for every `k`-seed.

## 0. What Tao says (re-read 2026-12-07)

* van Doorn–Tao, [arXiv:2512.01087](https://arxiv.org/abs/2512.01087) v2 §1.3: the best finite bounds are
  `log² N · log log N ≪ ES_N ≪ N^{11/15} exp(O(log N/√(log log N)))`, established by Konyagin [9]. "It is likely that the
  constructions in [9] can be modified to generate an infinite sequence … with squarefree sums such that
  `log² N log log N ≪ |A ∩ [N]|` for all large N, although we will not do so here. Assuming that this is the case, such a
  sequence would obey the upper bound `a_j ≪ exp(O(j^{1/2}/log^{1/2} j))`."
* Tao's comment on the problem page (2 Dec 2025): "If there was a way to paste these constructions together for various N,
  this would give an example with `a_j ≪ exp(O(j^{1/2}/log^{1/2} j))` … but we have not checked whether such a pasting is possible."
* vDT v2 §4.4 (Theorem 6(ii)): if `A ∩ [x]` occupies every nonzero class mod `p²` for every `p ≤ log x`, then any `n` with
  every `n + a` squarefree is `≡ 0 (mod ∏ p²)`. That is a *saturation forces rigidity* mechanism, for a different property (Q).
* **Konyagin's construction could not be read.** Izv. Math. 68 (2004) 493–520 is paywalled (IOP), and mathnet.ru did not serve
  the full text to a script. I therefore do **not** describe its content. Everything below concerns pasting *any* finite blocks,
  not Konyagin's specifically.

## 1. Rigidity of saturated patterns (the precise obstruction to naive pasting)

For a finite `A` with squarefree sums and an odd prime `p`, the residue set `R_p(A) ⊂ ℤ/p²` is a **half-system**: no two of its
elements, equal or not, sum to `0`. It is **saturated** if `2|R_p(A)| + 1 = p²`, the maximum.

**Theorem R** (core statements Lean-checked in `lean/Erdos1103Rigidity.lean`).
Let `R, S ⊂ ℤ/q` with `q` odd, and suppose `R` is a saturated half-system.
1. (`mem_iff_of_saturated`) `x` is admissible against `R`, meaning `x ≠ 0` and `x + r ≠ 0` for all `r ∈ R`, iff `x ∈ R`.
2. (`eq_zero_of_add_eq`) If `t + R = R` then `t = 0`. This only needs `2|R| + 1 = q`: summing gives `|R|·t = 0`, and `|R|` is
   a unit because `2|R| ≡ −1`.
3. (`glue_unique`) If `S` is also saturated and both `t + S ⊆ R` and `t' + S ⊆ R`, then `t = t'`.

**Corollary R′ (written from R and CRT).** Let `A` and `B` have squarefree sums and both be saturated at every odd `p ≤ z`.
The shifts `t ∈ ℤ` for which `A ∪ (t + B)` has squarefree sums all lie in **one residue class** modulo
`W_z = 4 ∏_{3≤p≤z} p²`.
* ⟨1⟩1. Fix an odd `p ≤ z`. Each `t + b` must satisfy `p² ∤ 2(t+b)` and `p² ∤ (t+b) + a`, so `t + b mod p²` is admissible
  against `R_p(A)`. By R.1, `t + R_p(B) ⊆ R_p(A)`. By R.3, `t` is unique mod `p²`.
* ⟨1⟩2. Mod 4, all elements agree (`mod_four_eq`, Lean-checked), so `t ≡ a₁ − b₁ (mod 4)`.
* ⟨1⟩3. Combine by CRT. ∎

The same argument without saturation of `B` gives at most `∏_{p≤z} N_p` admissible classes mod `W_z`, where
`N_p = #{t mod p² : t + R_p(B) ⊆ R_p(A)}`.

**Computed (`glue_shifts.py`).** Take `A` = the greedy prefix with 1543 terms, saturated at every odd `p ≤ 31`.
* `B` = greedy sequence started at 3 (`3, 7, 19, 23, 39, …`): `N_3 = 4, 1, 0` for `|B| = 1, 2, 3`. A block of **three**
  elements already cannot be translated onto `A` at all. By `|B| = 10`, `N_p = 0` at every `p ≤ 13`.
* `B` = `A`'s own prefix: `N_p = 1` (only `t ≡ 0`) at every `p ≤ 13` once `B` is saturated. So any nonzero shift is a
  multiple of `W_z`.

**What this says about pasting (heuristic consequence, labelled).** A block of size `m` that is saturated up to
`z ≈ √(2m)` can be pasted only at shifts in a single class mod `W_z = e^{(2√2+o(1))√m}`. If that class behaves like a
random point of `[0, W_z)`, the pasted block sits at height about `e^{(2√2+o(1))√m}`, so the `j`-th term is near
`exp(O(√j))`. That is exactly the order of Hu's claim and of Theorem G, and it is a structural reason why an "iterate a
finite extension" argument stops there. To reach Tao's rate, each new block must instead be **built inside the inherited
pattern**, with `R_p(B) ⊆ R_p(A)` and no shift. That turns pasting into a sieve problem in `(X, 2X]` relative to `A`, which is
the next lemma.

## 2. The deciding lemma: long-interval extension counts (LI)

Let `δ(A) = ¼ ∏_{p odd} (1 − (1 + r_p(A))/p²)` (eponym note; written) and `δ_k = min_{|A|=k} δ(A)`.

**Hypothesis LI(η)** (conjectural). There is a function `η(k) = o(√k / log k)` such that the following holds. For every finite
`A ⊂ [1, 2X]` with squarefree sums and `|A| = k`, if `X·δ(A) ≥ e^{η(k)}`, then
`#{x ∈ (X, 2X] \ A : A ∪ {x} has squarefree sums} ≥ ½ X δ(A)`.

LI is a *long-interval* statement. It requires only `X ≈ e^{o(√k/log k)}/δ(A)`, far below the small-prime period
`W ≈ e^{2.8√k}`, so CRT cannot supply it. Theorem G (conditional background) proves only the weak form
`count ≥ X e^{−C√k}` once `X ≥ e^{C√k}`.

**Lemma D (written).** `−log δ_k = O(√k / log k)`, and `δ(A) ≥ δ_k` for every `k`-set.
* ⟨1⟩1. `r_p(A) ≤ min(k, (p²−1)/2)` (Lean-checked: `two_mul_card_residues_lt`), so each Euler factor is at least the factor of
  `δ_k`, and `δ(A) ≥ δ_k`.
* ⟨1⟩2. For `p ≤ √(2k+2)`, each factor is `≥ (p²−1)/(2p²) ≥ 4/9`. There are `π(√(2k+2)) = O(√k/log k)` such factors.
* ⟨1⟩3. For `p > √(2k+2)`, each factor is `≥ e^{−2(k+1)/p²}`. The sum is `≤ 2(k+1)·6.34/(z log z) = O(√k/log k)`
  (Rosser–Schoenfeld, as in `NEXT-TERM-GAP.md` ⟨1⟩7). ∎
The eponym note (written) gives the sharp form `−log δ_k ∼ c₀√k/log k` with `c₀ = 4 log(1+√2) ≈ 3.526`.

**Theorem C (conditional on LI; written).** Assume LI(η). Then there is an infinite `A` with squarefree sums such that
`|A ∩ [1, N]| ≥ (4/c² − o(1)) (log N · log log N)²` and `a_j ≤ exp((c + o(1)) √j / log j)`.
Here `c` is any constant with `−log δ_k + η(k) ≤ (c+o(1))√k/log k`; with the eponym asymptotic, `c = c₀`.

Proof.
* ⟨1⟩1. *Construction.* For `i = 1, 2, …` put `Y = 2^i`. While `Y·δ(A) ≥ e^{η(|A|)}`, LI gives a legal `x ∈ (Y, 2Y] \ A`,
  and we add it. Elements of later blocks are larger, so ordering is automatic.
* ⟨1⟩2. *Block i adds terms at least until `|A| = K(Y)`*, where `K(Y) = max{k : log Y ≥ −log δ_k + η(k)}`. This holds because
  `δ(A) ≥ δ_k` (Lemma D ⟨1⟩1) and `δ_k` is nonincreasing in `k`, since each factor is nonincreasing.
* ⟨1⟩3. Hence `|A ∩ [1, 2Y]| ≥ K(Y)`. Solving `log Y = (c+o(1))√K/log K` gives `√K ∼ (2/c)·log Y·log log Y`, so
  `K(Y) ≥ (4/c² − o(1))(log Y log log Y)²`. ∎
* ⟨1⟩4. Inverting: for `j ≤ K(Y)`, `a_j ≤ 2Y`, so `log a_j ≤ (c+o(1))√j/log j`. ∎

**Comparison (all upper bounds are for some infinite `A`).**

| result | `a_j ≤` | equivalently `|A ∩ [N]| ≫` | status |
|---|---|---|---|
| van Doorn–Tao Thm 7 | `exp(C j/log j)` | `log N · log log N` | published (arXiv) |
| Hu (unrefereed) / our Theorem G (greedy) | `exp(C√j)` | `log² N` | unrefereed / written |
| Tao's pasting heuristic (vDT §1.3) | `exp(O(√(j/log j)))` | `log² N · log log N` | heuristic |
| **Theorem C (conditional on LI)** | `exp((c₀+o(1))√j/log j)` | `(log N · log log N)²` | **conditional** |
| lower bounds: vDT Thm 8 / Konyagin | `a_j ≫ j^{4/3}` / `j^{15/11−o(1)}` | `N^{3/4}` / `N^{11/15+o(1)}` | published |

If LI holds, it beats Tao's heuristic by a factor `√(log j)` in the exponent. It would also give
`ES_N ≫ (log N log log N)²` for the finite problem #1109, a `log log N` factor above Konyagin's lower bound
`log² N log log N` as quoted in vDT. It is consistent with all known upper bounds.

## 3. Evidence for LI (computed)

`legal_count.c` counts legal extensions exactly in dyadic windows `(2^i, 2^{i+1}]`, `i ≤ 30`, for greedy prefixes
`k ∈ {50, 100, 200, 400, 800, 1200}`. `li_ratio.py` divides each count by `X·δ(A_k)`, a floating-point diagnostic with the
Euler product truncated at `p ≤ 3000`.
* All 61 windows: the ratio lies in `[0.842, 1.138]`. In the 42 windows with `Xδ ≥ 1000` it lies in `[0.974, 1.039]`.
* Example: `k = 1200`, `X = 2^30`. Count 268, predicted 271.2, ratio 0.988. Here `X ≈ 271/δ(A_k)` while the small-prime
  period is `W_49 = e^{81.9} ≫ X = e^{20.8}`. LI's main term already holds at the scale `1/δ`, far below the CRT scale.
* The small deficit, about 1% at larger `k`, matches the omitted primes `3000 < p ≤ √(4X)`: their factor is about
  `1 − (k+1)Σ_{p>3000} p^{-2}`.
* Together with the exponential law for greedy gaps (`NEXT-TERM-GAP.md` §5), this is the evidence that the
  `(log N log log N)²` rate is real and not just conditional bookkeeping.

## 4. Self-audit

* **Forward.** R′ needs `p` odd so that `p² ∤ 2x ⇔ x ≢ 0`; that is included. R.3 needs `|S| = |R|`, which both saturations
  give. In C ⟨1⟩2, `δ_k` nonincreasing is used with `δ(A) ≥ δ_{|A|}`; both hold factorwise. In C ⟨1⟩1, legality inside a block
  is relative to the whole current `A`, including earlier block elements. That is exactly what LI quantifies over.
* **Reverse.** C's conclusion needs `K(Y) → ∞` with the stated rate. That needs Lemma D (for `c` arbitrary but finite) or the
  eponym asymptotic (for `c₀`), plus LI at every step. LI is the only unproved input. R′'s conclusion needs only R.1, R.3, the
  mod-4 lemma and CRT; all but CRT are Lean-checked.
* **Weakest link.** LI itself. It is uniform over *all* seeds, including adversarial residue patterns. A short-interval
  sieve-level obstruction (`NEXT-TERM-GAP.md` ⟨1⟩3–⟨1⟩7: Brun-type error terms cost `e^{O(√k)}`) is why we cannot prove it.
  The natural adversarial pattern, Erdős's "lower half" `t < p²/2`, cannot carry a large saturated seed: elements `a` with a
  prime in `(√a, √(2a)]` are excluded, as on the problem page. Whether some other pattern defeats LI is open.
* A greedy-only version of LI (for greedy prefixes) would already give Theorem C for the greedy sequence. That may be easier.

## 5. Gap register (new items)

5. Prove LI, or a version with `η(k) = o(√k/log k)` for greedy prefixes only. This is the decisive lemma.
6. Read Konyagin 2004 (needs library access) and check whether his finite construction can be run *inside an inherited
   pattern*, as R′ forces. If so, Tao's `exp(O(√(j/log j)))` would follow without LI.
7. Theorem R is elementary. Its counterpart for property Q is visible in vDT §4.4; check the literature before claiming
   anything about it.

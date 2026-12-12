# Sidon #30 Joint 2 × Erdős 153 certificate bridge — anchored promotion test

Exact labels: **PURE** = Lean-compiled here · **WRITTEN** = proof on paper,
not Lean-checked · **COMPUTATIONAL** = exact finite checker ·
**CONDITIONAL** = modulo the merged two-joint spec interface ·
**OPEN** = not proved. Clone inherits the plan, never the status:
the 153 Bendkule bound (28.0121689, written + exact matrix replay,
Lean core PR38) transfers **zero** proof status to Sidon #30.
No epsilon or coefficient claim is made anywhere in this directory.

## 1. The anchored object (WRITTEN definitions)

For Sidon `A ⊆ [0,N]`, anchors `S ⊆ ℤ`, window length `W ≥ 1`:

- anchored count `c_s = |A ∩ [s, s+W)|`, naive budget `Σ_{s∈S} c_s ≤ |S|·W`;
- anchored Gram `G_{s,t} = |{x ∈ [0,W) : x+s ∈ A ∧ x+t ∈ A}|`, so
  `G_{s,s} = c_s` and `G = M Mᵀ` for `M_{s,x} = 1[x+s ∈ A]` (PSD);
- **Sidon cap:** `s ≠ t ⟹ G_{s,t} ≤ 1` — two anchored pairs at the same
  lag `t−s` would be a repeated difference. Naive cap is only `G_{s,t} ≤ W`.
- **Anchored, not translation-invariant:** `c_s` and `G_{s,t}` see the
  absolute position `s` (endpoint distance), unlike the 153 statistic,
  which sees only the lag/difference multiset. Homometric witness
  (COMPUTATIONAL, `check.py`): `A={0,1,4,10,12,17}`,
  `B={0,1,8,11,13,17}` have identical difference multisets but anchored
  counts at `s=0, W=5` are `3 ≠ 2`. Any certificate depending only on
  lags is blind to this pair — that is the 153 class, killed for the
  Sidon middle (see kill list).

## 2. Certificate inequality (WRITTEN, elementary)

For rational weights `v : S → ℚ≥0`, put `y_x = Σ_s v_s·1[x+s ∈ A]`.
Cauchy over `x ∈ [0,W)`, then expand `Σ_x y_x² = vᵀGv` and apply the cap:

```
(Σ_s v_s c_s)²  ≤  W · ( Σ_s v_s² c_s  +  Σ_{s≠t} v_s v_t )        (★)
```

Unweighted (`v ≡ 1`): `(Σc)² ≤ W(Σc + |S|²)`, i.e. average anchored
count `≲ √W + W/|S|`, beating the naive `W` — the classic mechanism,
now with position-dependent `v` as the new degree of freedom.
A general PSD template matrix `M` may replace `vvᵀ` only with an exact
rational PSD certificate (LDLᵀ, or strict Gershgorin diagonal dominance
with positive diagonal — sufficient, not necessary); rank-1 `v` needs
no Gershgorin step, `vᵀGv ≥ 0` is the PSD fact.

## 3. Exact promotion test (quantifiers pinned; OPEN to satisfy)

The bridge is promoted iff **all** of the following hold, with one
uniform margin — per-family or per-`N` margins do not count:

> ∃ `δ ∈ ℚ, δ > 0`, ∃ `N₀`, ∀ `N ≥ N₀`, ∃ template `(S_N, W_N, v_N)`
> with `v_N(s)` depending on the absolute anchor position / endpoint
> distance class of `s` (not only on lags), such that
> ∀ `A ⊆ [0,N]` Sidon satisfying the Joint-1 profile hypotheses
> `H_N(A)` (endpoint + middle profiles, normalized defect `≤ η_N → 0`,
> imported verbatim from the merged two-joint spec — CONDITIONAL
> interface, not reproved here), writing
> `D_N ≤ Σ_s v_s c_s` (profile **demand**, to be derived from Joint 1)
> and `Σ_s v_s² c_s ≤ B_N` (profile **upper** charge, likewise):
>
> ```
> D_N²  ≥  (1 + δ) · W_N · ( B_N + Σ_{s≠t} v_s v_t )                (P)
> ```
>
> Then (★) contradicts `Σ v_s c_s ≥ D_N`: no Sidon `A` satisfies
> `H_N(A)` for `N ≥ N₀`, which is exactly Joint 2's positive-defect
> conclusion through the two-joint composition.

Finite, checkable shadow of (P): given explicit rational
`(S, W, v, D, B)`, (P) is exact rational arithmetic — a checker
verifies it in milliseconds; what is OPEN is deriving uniform
`D_N, B_N, δ` from Joint 1. Demand `D_N` alone never suffices:
without the upper charge `B_N`, (★) has no contradiction to give.

## 4. What is proved here

**PURE** (`Anchored153.lean`, core-only, Nat-scaled, no Mathlib):
`sum_le_length_mul` (naive `|S|·W` budget), `sumSq_le_mul_sum`
(quadratic charge `≤ W·Σc`), `sumSq_lt_mul_sum_of_partial` (strict
iff a genuinely partial window `0 < c < W` exists — full/empty windows
are the exact boundary), `gram_det_nonneg_shadow` (`g² ≤ a·b`),
`two_mul_le_add_sq` (`2ab ≤ a²+b²`, the `[[1,−1],[−1,1]]` PSD test),
`anchored_two_charge_le/lt_naive` (Sidon cap `g ≤ 1` gives two-window
charge `≤ 2W+2 < 4W` naive for `W > 1`; `W = 1` boundary equality).

**COMPUTATIONAL** (`check.py`, exact integers/Fractions, explicit
`check()` so `-O` runs identical controls): positive Sidon Gram
factorisation `G = MMᵀ`, cap, PSD det, charge; homometric `3 ≠ 2`
separation; falsifiers (non-Sidon cap violation `g=3`, fake Gram
`[[1,2],[2,1]]` det `−3`, over-full count); boundaries (`W=1`, full,
empty, unit window); exhaustive sweep of all Sidon subsets of `[0,9)`
× anchor pairs × `W ∈ [2,6)`: 11,760 anchored pairs, cap + PSD +
charge all hold. Finite evidence only — not a uniform statement.

**OPEN:** Joint 1, Joint 2, uniform `(D_N, B_N, δ)` in (P), the 153
analytic reduction and degree-120 checker, every epsilon/coefficient
consequence.

## 5. Kill list

- Translation-invariant / lag-only weights or statistics (153 class):
  blind on the homometric pair above. Dead for the middle.
- Finer grids / kernel tuning inside the symmetric framework: floor
  already reached; does not change what the template can see.
- Naive budget `|S|·W` alone; demand `D_N` without upper charge `B_N`.
- Strictness from full or empty windows, or at `W = 1`: equality cases.
- Non-uniform `δ` (per family / per `N`): not Joint 2.
- Status inheritance from 153's 28.0121689 or from the finite shadow
  here to any coefficient claim. Clone = plan only.

## 6. Next flip (one lemma)

**Anchored weight lemma:** exhibit one endpoint-distance weight
template `v_N` and Joint-1-derived `D_N, B_N` satisfying (P) with
uniform `δ > 0` — or prove the dual obstruction that every anchored
`v` in the class has margin `≤ 0` at saturation scaling, which kills
this certificate class cleanly and redirects Joint 2. Smallest first
test: evaluate the margin `D² / (W(B + Σ_{s≠t}v_s v_t)) − 1` on the
endpoint-cluster profile at saturation scaling for a one-parameter
family of position-dependent `v`; sign of the supremum decides.

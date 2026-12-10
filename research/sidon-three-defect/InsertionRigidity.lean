import Mathlib

/-! # Single-insertion rigidity: the integrated deletion floor

Written source (verified by exact replay, see `INSERTION-RIGIDITY-VERIFICATION.md`):
Svyable/unsolved-math-lab, branch `research/sidon-three-defect-stability`,
commit `f2ca19b4ce604aa3f570b3332501072c819751fe`,
`research/sidon-three-defect/INSERTION-INTEGRATED.md`
("Integrating the insertion matching improves the deletion barrier"),
with the finite replay `research/sidon-three-defect/insertion-integrated.mjs`.

## What this file proves

Let `D` be a perfect cyclic difference set of size `m` modulo `v`, cut into
`[0, v)`, and let `x ∈ [0, v)` be an inserted point outside `D`.  Write `d` for
the number of deletions from `D` needed to repair the insertion into a linear
Sidon set, `Δ` for the largest absolute interval count error of `D` from
uniform density, and `γ = max (x / v, 1 - x / v)`.  The written argument
proves the integrated inequality

    (m - 4d - 4Δ)₊² ≤ 8m [(2 + |2x/v - 1|) Δ + 4γd],

and from it, uniformly in the cut and in `x`, the asymptotic deletion floor

    d ≥ ((5 - 2√6) / 4 - o(1)) m ≈ (0.025255 - o(1)) m,

i.e. a **2.53% deletion floor** in the same circumference.  This improves the
single-threshold bound `d ≥ m/72 - 7Δ/9` (floor `1/72 ≈ 1.389%`) of
`insertion-matching-rigidity.md` (Svyable/formal-conjectures, branch
`research/cyclic-defect-edit-stability`, commit `a7cc9df`) by integrating the
witness costs over all thresholds instead of selecting one.

## Status and scope

The matching combinatorics (involution, witness uniqueness, intact-orbit
count), the threshold-count estimate, and the discrepancy bound are taken
here as **explicit hypotheses** (`hcount`, `hpot`, `hdisc` below), each
labelled with the written lemma it stands for.  They are NOT proved in this
file, and they are NOT hidden: every theorem below is conditional on exactly
those inputs, with no `sorry`.  The Fourier estimate `Δ = o(m)` is likewise
an explicit hypothesis in the asymptotic corollary, packaged as `Δ ≤ ε * m`
with an explicit error term.  What IS proved here, from those inputs, is the
complete analytic comparison: wrap geometry, the discrete layer-cake
integration of the threshold counts, the squared inequality, and the
closed-form asymptotic floor `(5 - √(24 + 32ε + 2/m)) / 4` for `d / m`.

No improved Erdős #30 bound is asserted: this is a rigidity lemma about
insertions into a Singer core, not a Sidon coefficient bound.
-/

namespace InsertionRigidity

/-- Wrap geometry, upper case: if `y + u = x + w + v` with `y, u < v` and
`0 ≤ w`, then `y, u > x` and the `g`-orbit mean is `w`.
Reproduces `upper_wrap_geometry` of `InsertionMatchingRigidity.lean`
(Svyable/formal-conjectures, `research/cyclic-defect-edit-stability`). -/
theorem upper_wrap_geometry (v x y u w : ℝ)
    (hy : y < v) (hu : u < v) (hw : 0 ≤ w)
    (h : y + u = x + w + v) :
    x < y ∧ x < u ∧
      ((2 * y - x - v) + (2 * u - x - v)) / 2 = w := by
  constructor
  · linarith
  constructor
  · linarith
  · linarith

/-- Wrap geometry, lower case: if `y + u = x + w - v` with `0 ≤ y, u` and
`w < v`, then `y, u < x` and the `g`-orbit mean is `v - w`.
Reproduces `lower_wrap_geometry` of `InsertionMatchingRigidity.lean`. -/
theorem lower_wrap_geometry (v x y u w : ℝ)
    (hy : 0 ≤ y) (hu : 0 ≤ u) (hw : w < v)
    (h : y + u = x + w - v) :
    y < x ∧ u < x ∧
      ((x - 2 * y) + (x - 2 * u)) / 2 = v - w := by
  constructor
  · linarith
  constructor
  · linarith
  · linarith

/-- Orbit `g`-sum, upper case (the mean identity behind `upper_wrap_geometry`). -/
theorem upper_orbit_sum (v x y u w : ℝ)
    (h : y + u = x + w + v) :
    (2 * y - x - v) + (2 * u - x - v) = 2 * w := by
  linarith

/-- Orbit `g`-sum, lower case. -/
theorem lower_orbit_sum (v x y u w : ℝ)
    (h : y + u = x + w - v) :
    (x - 2 * y) + (x - 2 * u) = 2 * (v - w) := by
  linarith

/-- The two extreme witness intervals bound: with `τ i` the normalized orbit
mean potential of intact vertex `i`, at most `4 * m * τ i` grid thresholds
`j / (4m)`, `1 ≤ j ≤ 2m`, lie strictly below `τ i`.  The `j ≥ 1` (rather
than `j ≥ 0`) is what makes the count `≤ 4mτ` instead of `≤ 4mτ + 1`. -/
theorem card_filter_lt_le {m : ℕ} (hm : 0 < m) (τ : ℝ) (hτ : 0 ≤ τ) :
    (((Finset.Icc 1 (2 * m)).filter
      (fun j => (j : ℝ) / (4 * (m : ℝ)) < τ)).card : ℝ) ≤ 4 * (m : ℝ) * τ := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h4 : (0 : ℝ) < 4 * (m : ℝ) := by
    exact mul_pos (by norm_num) hmR
  set X : ℝ := 4 * (m : ℝ) * τ with hX
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hmR)) hτ
  have hsub : (Finset.Icc 1 (2 * m)).filter
      (fun j => (j : ℝ) / (4 * (m : ℝ)) < τ) ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    obtain ⟨⟨hj1, -⟩, hjlt⟩ := hj
    refine ⟨hj1, ?_⟩
    apply Nat.le_floor
    have hjX : (j : ℝ) < X := by
      rw [div_lt_iff₀ h4] at hjlt
      rw [hX]
      linarith [hjlt]
    exact le_of_lt hjX
  calc (((Finset.Icc 1 (2 * m)).filter
        (fun j => (j : ℝ) / (4 * (m : ℝ)) < τ)).card : ℝ)
      ≤ ((Finset.Icc 1 ⌊X⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = (⌊X⌋₊ : ℝ) := by
        rw [Finset.card_Icc]
        simp
    _ ≤ X := Nat.floor_le hX0

/-- Double counting: summing the per-vertex threshold counts over vertices
equals summing the per-threshold vertex counts over thresholds. -/
theorem sum_card_filter_eq {ι : Type*} [Fintype ι] (m : ℕ) (τ : ι → ℝ) :
    (∑ i, (((Finset.Icc 1 (2 * m)).filter
      (fun j => (j : ℝ) / (4 * (m : ℝ)) < τ i)).card : ℝ))
      = ∑ j ∈ Finset.Icc 1 (2 * m),
        ((Finset.univ.filter
          (fun i => (j : ℝ) / (4 * (m : ℝ)) < τ i)).card : ℝ) := by
  have key : ∀ i : ι, (((Finset.Icc 1 (2 * m)).filter
      (fun j => (j : ℝ) / (4 * (m : ℝ)) < τ i)).card : ℝ)
      = ∑ j ∈ Finset.Icc 1 (2 * m),
        (if (j : ℝ) / (4 * (m : ℝ)) < τ i then (1 : ℝ) else 0) := by
    intro i
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp only [Nat.cast_one]
  simp_rw [key, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp only [Nat.cast_one]

/-- Gauss sum over `Icc 1 n`, by induction peeling off the top element
(`Finset.sum_Icc_succ_top`). -/
theorem sum_Icc_one_id (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero =>
    have h : Finset.Icc 1 0 = (∅ : Finset ℕ) :=
      Finset.Icc_eq_empty (by omega)
    rw [h]
    simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    rw [ih]
    push_cast
    ring

/-- The discrete grid sum: summing the positive parts `(A - j)₊` over the
grid `j = 1, …, 2m` recovers `(A - 1)₊² / 2`.  This is the discrete form of
`∫₀^∞ (A - 4mt)₊ dt = A² / (8m)`; the `- 1` is the grid discretization loss
and is asymptotically irrelevant (it contributes `O(1/m)` after scaling). -/
theorem grid_sum_ge {m : ℕ} (hm : 0 < m) {A : ℝ} (hAm : A ≤ (m : ℝ)) :
    ∑ j ∈ Finset.Icc 1 (2 * m), max (A - (j : ℝ)) 0
      ≥ (max (A - 1) 0) ^ 2 / 2 := by
  by_cases hA : A ≤ 1
  · have hmax : max (A - 1) 0 = 0 := by
      simp [max_eq_right (by linarith : A - 1 ≤ 0)]
    rw [hmax]
    simp
  · push_neg at hA
    set n := ⌊A⌋₊ with hn
    have hn1 : 1 ≤ n := Nat.le_floor (by linarith : (1 : ℝ) ≤ A)
    have hnA : (n : ℝ) ≤ A := Nat.floor_le (by linarith : (0 : ℝ) ≤ A)
    have hAn : A < (n : ℝ) + 1 := Nat.lt_floor_add_one A
    have hn2m : n ≤ 2 * m := by
      have hnm : n ≤ m := by
        have hle : (n : ℝ) ≤ (m : ℝ) := le_trans hnA (by exact_mod_cast hAm)
        exact_mod_cast hle
      omega
    have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 (2 * m) :=
      Finset.Icc_subset_Icc_right hn2m
    have hsum : ∑ j ∈ Finset.Icc 1 (2 * m), max (A - (j : ℝ)) 0
        ≥ ∑ j ∈ Finset.Icc 1 n, (A - (j : ℝ)) := by
      calc ∑ j ∈ Finset.Icc 1 n, (A - (j : ℝ))
          ≤ ∑ j ∈ Finset.Icc 1 n, max (A - (j : ℝ)) 0 :=
            Finset.sum_le_sum (fun j _ => le_max_left _ _)
        _ ≤ ∑ j ∈ Finset.Icc 1 (2 * m), max (A - (j : ℝ)) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun j _ _ => le_max_right _ _)
    have hgauss : ∑ j ∈ Finset.Icc 1 n, (A - (j : ℝ))
        = (n : ℝ) * A - (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ j ∈ Finset.Icc 1 n, (A : ℝ) = (n : ℝ) * A := by
        rw [Finset.sum_const, Finset.card_Icc]
        simp [nsmul_eq_mul]
      have h2 : ∑ j ∈ Finset.Icc 1 n, (j : ℝ)
          = (n : ℝ) * ((n : ℝ) + 1) / 2 :=
        sum_Icc_one_id n
      rw [h1, h2]
    rw [hgauss] at hsum
    have hmax : max (A - 1) 0 = A - 1 := max_eq_left (by linarith)
    rw [hmax]
    have hθ0 : (0 : ℝ) ≤ A - (n : ℝ) := by linarith
    have hθ1 : (0 : ℝ) ≤ 1 - (A - (n : ℝ)) := by linarith
    nlinarith [mul_nonneg hθ0 hθ1]

/-- Discrete layer cake: if the threshold counts of the normalized orbit
mean potentials `τ` satisfy the matching/discrepancy estimate
`#{τ > j / (4m)} ≥ (A - j)₊` at every grid point, then the total potential
satisfies `∑ τ ≥ (A - 1)₊² / (8m)`.  In the application `A = m - 4d - 4Δ`.
The hypothesis `hcount` is the conjunction, in threshold form, of the
written matching lemma (at least `m - 4d` intact vertices) and the written
threshold-count lemma (`#{τ ≤ t} ≤ 4tm + 4Δ`); see
`INSERTION-INTEGRATED.md`, "Integrate rather than selecting one threshold". -/
theorem sum_ge_of_threshold_count {ι : Type*} [Fintype ι] (τ : ι → ℝ)
    (hτ : ∀ i, 0 ≤ τ i) (m : ℕ) (hm : 0 < m) (hcard : Fintype.card ι = m)
    {A : ℝ} (hAm : A ≤ (m : ℝ))
    (hcount : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m →
      ((Finset.univ.filter (fun i => (j : ℝ) / (4 * (m : ℝ)) < τ i)).card : ℝ)
        ≥ max (A - (j : ℝ)) 0) :
    ∑ i, τ i ≥ (max (A - 1) 0) ^ 2 / (8 * (m : ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h4 : (0 : ℝ) < 4 * (m : ℝ) := mul_pos (by norm_num) hmR
  have h1 : ∑ i, τ i ≥ (1 / (4 * (m : ℝ))) * ∑ j ∈ Finset.Icc 1 (2 * m),
      ((Finset.univ.filter (fun i => (j : ℝ) / (4 * (m : ℝ)) < τ i)).card : ℝ) := by
    have hper : ∀ i, τ i ≥ ((Finset.Icc 1 (2 * m)).filter
        (fun j => (j : ℝ) / (4 * (m : ℝ)) < τ i)).card / (4 * (m : ℝ)) := by
      intro i
      rw [div_le_iff₀ h4]
      have hcard := card_filter_lt_le hm (τ i) (hτ i)
      linarith [hcard]
    calc ∑ i, τ i
        ≥ ∑ i, (((Finset.Icc 1 (2 * m)).filter
            (fun j => (j : ℝ) / (4 * (m : ℝ)) < τ i)).card / (4 * (m : ℝ))) :=
          Finset.sum_le_sum (fun i _ => hper i)
      _ = (1 / (4 * (m : ℝ))) * ∑ i, (((Finset.Icc 1 (2 * m)).filter
            (fun j => (j : ℝ) / (4 * (m : ℝ)) < τ i)).card : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = (1 / (4 * (m : ℝ))) * ∑ j ∈ Finset.Icc 1 (2 * m),
            ((Finset.univ.filter
              (fun i => (j : ℝ) / (4 * (m : ℝ)) < τ i)).card : ℝ) := by
          rw [sum_card_filter_eq]
  have h2 : ∑ j ∈ Finset.Icc 1 (2 * m),
      ((Finset.univ.filter (fun i => (j : ℝ) / (4 * (m : ℝ)) < τ i)).card : ℝ)
      ≥ ∑ j ∈ Finset.Icc 1 (2 * m), max (A - (j : ℝ)) 0 := by
    apply Finset.sum_le_sum
    intro j hj
    exact hcount j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  have h3 := grid_sum_ge hm hAm
  have h4' : (1 / (4 * (m : ℝ))) * ∑ j ∈ Finset.Icc 1 (2 * m),
      ((Finset.univ.filter (fun i => (j : ℝ) / (4 * (m : ℝ)) < τ i)).card : ℝ)
      ≥ (1 / (4 * (m : ℝ))) * ((max (A - 1) 0) ^ 2 / 2) := by
    apply mul_le_mul_of_nonneg_left _ (by
      exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (le_of_lt hmR)))
    exact le_trans h3 h2
  have h5 : (1 / (4 * (m : ℝ))) * ((max (A - 1) 0) ^ 2 / 2)
      = (max (A - 1) 0) ^ 2 / (8 * (m : ℝ)) := by
    have hmn : (m : ℝ) ≠ 0 := ne_of_gt hmR
    field_simp
    ring
  linarith [h1, h4', h5]

/-- The integrated squared inequality, from the two written inputs.

`hcount` is the threshold form of the matching + threshold-count lemmas;
`hpot` is the potential comparison (intact potential, minus the non-intact
penalty `4γd`, bounds the normalized total potential `G`); `hdisc` is the
written discrepancy bound `|G| ≤ (2 + |2x/v - 1|) Δ` (summation by parts
against the interval discrepancy `Δ`).

Conclusion: `(m - 4d - 4Δ - 1)₊² ≤ 8m [(2 + |2x/v - 1|) Δ + 4γd]`.
The `- 1` inside the positive part is the grid discretization loss from
`sum_ge_of_threshold_count`; the written inequality has no `- 1` (it
integrates over real thresholds).  The loss is `O(1/m)` after scaling and
does not affect the asymptotic floor. -/
theorem integrated_squared_bound {ι : Type*} [Fintype ι] (τ : ι → ℝ)
    (hτ : ∀ i, 0 ≤ τ i) (m : ℕ) (hm : 0 < m) (hcard : Fintype.card ι = m)
    (d Δ γ : ℝ) (hd : 0 ≤ d) (hΔ : 0 ≤ Δ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x v : ℝ) (hv : 0 < v) (G : ℝ)
    (hcount : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m →
      ((Finset.univ.filter (fun i => (j : ℝ) / (4 * (m : ℝ)) < τ i)).card : ℝ)
        ≥ max ((m : ℝ) - 4 * d - 4 * Δ - (j : ℝ)) 0)
    (hpot : ∑ i, τ i - 4 * γ * d ≤ G)
    (hdisc : |G| ≤ (2 + |2 * x / v - 1|) * Δ) :
    (max ((m : ℝ) - 4 * d - 4 * Δ - 1) 0) ^ 2
      ≤ 8 * (m : ℝ) * ((2 + |2 * x / v - 1|) * Δ + 4 * γ * d) := by
  have hAm : (m : ℝ) - 4 * d - 4 * Δ ≤ (m : ℝ) := by linarith
  have hlayer := sum_ge_of_threshold_count τ hτ m hm hcard hAm hcount
  have hG : (max ((m : ℝ) - 4 * d - 4 * Δ - 1) 0) ^ 2 / (8 * (m : ℝ))
      ≤ (2 + |2 * x / v - 1|) * Δ + 4 * γ * d := by
    have hGle : G ≤ (2 + |2 * x / v - 1|) * Δ := le_trans (le_abs_self G) hdisc
    linarith [hlayer, hpot, hGle]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm8 : (0 : ℝ) < 8 * (m : ℝ) := by
    exact mul_pos (by norm_num) hmR
  rw [div_le_iff₀ hm8] at hG
  linarith [hG]

/-- The asymptotic deletion floor in closed form.

From the squared inequality, with the Fourier input packaged as the
explicit hypothesis `Δ ≤ ε * m` (`ε = o(1)` in the written argument) and
`γ ≤ 1`, `|2x/v - 1| ≤ 1` (so the discrepancy coefficient is at most `3`),
the deletion ratio `δ = d / m` satisfies

    δ ≥ (5 - √(24 + 32ε + 2/m)) / 4.

As `ε → 0` and `m → ∞` this tends to `(5 - 2√6) / 4 ≈ 0.0252551`, the
**2.53% floor**.  The proof is the quadratic argument of
`INSERTION-INTEGRATED.md`: dividing the squared inequality by `m²` gives
`(1 - 4δ)² ≤ 32δ` in the limit, whose smaller root is `(5 - 2√6) / 4`.
The `2/m` term carries the grid discretization loss; the `32ε` term carries
the discrepancy. -/
theorem asymptotic_floor (m : ℕ) (hm : 2 ≤ m) (d Δ : ℝ) (hd : 0 ≤ d)
    (hΔ : 0 ≤ Δ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hΔε : Δ ≤ ε * (m : ℝ)) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x v : ℝ) (hv : 0 < v) (hxv : |2 * x / v - 1| ≤ 1)
    (hsq : (max ((m : ℝ) - 4 * d - 4 * Δ - 1) 0) ^ 2
      ≤ 8 * (m : ℝ) * ((2 + |2 * x / v - 1|) * Δ + 4 * γ * d)) :
    (5 - Real.sqrt (24 + 32 * ε + 2 / (m : ℝ))) / 4 ≤ d / (m : ℝ) := by
  have hmpos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hmn : (m : ℝ) ≠ 0 := ne_of_gt hmR
  set δ := d / (m : ℝ) with hδ
  have hd_eq : d = δ * (m : ℝ) := by
    rw [hδ]
    field_simp
  have hδ0 : 0 ≤ δ := div_nonneg hd (le_of_lt hmR)
  have hm1 : (0 : ℝ) ≤ 1 / (m : ℝ) := div_nonneg zero_le_one (le_of_lt hmR)
  set S : ℝ := 24 + 32 * ε + 2 / (m : ℝ) with hS
  have hS0 : 0 ≤ S := by
    have h2 : (0 : ℝ) ≤ 2 / (m : ℝ) := div_nonneg (by norm_num) (le_of_lt hmR)
    linarith [hε0, h2]
  -- The crude-ratio case: if `m(1 - 4δ - 4ε) ≤ 1` then `δ` is already
  -- at least `1/4 - ε - 1/(4m)`, which exceeds the claimed floor.
  have hsqrt : 4 + 4 * ε + 1 / (m : ℝ) ≤ Real.sqrt S := by
    have hY0 : (0 : ℝ) ≤ 4 + 4 * ε + 1 / (m : ℝ) := by linarith [hε0, hm1]
    have hm2 : (1 : ℝ) / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hmR]
      have hmR2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [hmR2]
    have hε2 : ε ^ 2 ≤ ε / 4 := by
      have h : (0 : ℝ) ≤ ε * (1 / 4 - ε) := mul_nonneg hε0 (by linarith)
      have he : ε * (1 / 4 - ε) = ε / 4 - ε ^ 2 := by ring
      linarith [h, he]
    have hεm : ε / (m : ℝ) ≤ ε / 2 := by
      have e1 : ε / (m : ℝ) = ε * (1 / (m : ℝ)) := div_eq_mul_one_div ε _
      have e2 : ε / 2 = ε * (1 / 2 : ℝ) := div_eq_mul_one_div ε _
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hm2 hε0
    have hm2sq : (1 / (m : ℝ)) ^ 2 ≤ 1 / 4 := by
      have h := mul_le_mul hm2 hm2 hm1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have e : (1 / (m : ℝ)) ^ 2 = (1 / (m : ℝ)) * (1 / (m : ℝ)) := by ring
      rw [e]
      linarith [h]
    have hsq : (4 + 4 * ε + 1 / (m : ℝ)) ^ 2 ≤ S := by
      rw [hS]
      nlinarith [hm2, hε2, hεm, hm2sq, hε0]
    by_contra hlt
    push_neg at hlt
    have hsq2 : (Real.sqrt S) ^ 2 < (4 + 4 * ε + 1 / (m : ℝ)) ^ 2 := by
      apply sq_lt_sq' _ hlt
      have hnn := Real.sqrt_nonneg S
      linarith [hnn, hY0]
    rw [Real.sq_sqrt hS0] at hsq2
    linarith [hsq, hsq2]
  have hδ_of : (m : ℝ) * (1 - 4 * δ - 4 * ε) ≤ 1 →
      (5 - Real.sqrt S) / 4 ≤ δ := by
    intro h6
    have h8 : 1 - 4 * δ - 4 * ε ≤ 1 / (m : ℝ) := by
      rw [le_div_iff₀ hmR]
      have heq : (1 - 4 * δ - 4 * ε) * (m : ℝ)
          = (m : ℝ) * (1 - 4 * δ - 4 * ε) := by ring
      linarith [h6, heq]
    have h10 : (1 : ℝ) / (4 * (m : ℝ)) = (1 / (m : ℝ)) / 4 := by
      field_simp
      ring
    have hδ1 : 1 / 4 - ε - 1 / (4 * (m : ℝ)) ≤ δ := by linarith [h8, h10]
    linarith [hsqrt, hδ1, h10]
  -- The main case split: whether the positive part in `hsq` is active.
  by_cases hcase : (m : ℝ) - 4 * d - 4 * Δ - 1 ≤ 0
  · apply hδ_of
    have hA : (m : ℝ) - 4 * d - 4 * Δ
        = (m : ℝ) * (1 - 4 * δ - 4 * ε) + (4 * ε * (m : ℝ) - 4 * Δ) := by
      rw [hd_eq]
      ring
    have h7 : (0 : ℝ) ≤ 4 * ε * (m : ℝ) - 4 * Δ := by linarith [hΔε]
    linarith [hcase, hA, h7]
  · push_neg at hcase
    have hA1 : (m : ℝ) * (1 - 4 * δ - 4 * ε) - 1
        ≤ (m : ℝ) - 4 * d - 4 * Δ - 1 := by
      have hA : (m : ℝ) - 4 * d - 4 * Δ
          = (m : ℝ) * (1 - 4 * δ - 4 * ε) + (4 * ε * (m : ℝ) - 4 * Δ) := by
        rw [hd_eq]
        ring
      have h7 : (0 : ℝ) ≤ 4 * ε * (m : ℝ) - 4 * Δ := by linarith [hΔε]
      linarith [hA, h7]
    have hRHS : 8 * (m : ℝ) * ((2 + |2 * x / v - 1|) * Δ + 4 * γ * d)
        ≤ 8 * (m : ℝ) ^ 2 * (3 * ε + 4 * δ) := by
      have h1 : (2 + |2 * x / v - 1|) * Δ ≤ 3 * Δ := by
        have hle : 2 + |2 * x / v - 1| ≤ 3 := by linarith [hxv]
        exact mul_le_mul_of_nonneg_right hle hΔ
      have h2 : 4 * γ * d ≤ 4 * d := by
        have hgd : γ * d ≤ d := by
          have h := mul_le_of_le_one_left hd hγ1
          linarith [h]
        linarith [hgd]
      have h4 : (2 + |2 * x / v - 1|) * Δ + 4 * γ * d
          ≤ 3 * (ε * (m : ℝ)) + 4 * d := by linarith [h1, h2, hΔε]
      have h5 : 3 * (ε * (m : ℝ)) + 4 * d = (m : ℝ) * (3 * ε + 4 * δ) := by
        rw [hd_eq]
        ring
      calc 8 * (m : ℝ) * ((2 + |2 * x / v - 1|) * Δ + 4 * γ * d)
          ≤ 8 * (m : ℝ) * (3 * (ε * (m : ℝ)) + 4 * d) :=
            mul_le_mul_of_nonneg_left h4
              (mul_nonneg (by norm_num) (le_of_lt hmR))
        _ = 8 * (m : ℝ) ^ 2 * (3 * ε + 4 * δ) := by
            rw [h5]
            ring
    by_cases hY : (m : ℝ) * (1 - 4 * δ - 4 * ε) - 1 ≤ 0
    · apply hδ_of
      linarith [hY]
    · push_neg at hY
      have hmax1 : max ((m : ℝ) * (1 - 4 * δ - 4 * ε) - 1) 0
          ≤ max ((m : ℝ) - 4 * d - 4 * Δ - 1) 0 :=
        max_le_max (by linarith [hA1]) le_rfl
      have hsq1 : (max ((m : ℝ) * (1 - 4 * δ - 4 * ε) - 1) 0) ^ 2
          ≤ 8 * (m : ℝ) ^ 2 * (3 * ε + 4 * δ) := by
        have h := pow_le_pow_left₀ (le_max_right _ _) hmax1 2
        linarith [h, hsq, hRHS]
      have hmaxY : max ((m : ℝ) * (1 - 4 * δ - 4 * ε) - 1) 0
          = (m : ℝ) * (1 - 4 * δ - 4 * ε) - 1 :=
        max_eq_left (le_of_lt hY)
      rw [hmaxY] at hsq1
      have hquad0 : (1 - 4 * δ - 4 * ε - 1 / (m : ℝ)) ^ 2 ≤ 24 * ε + 32 * δ := by
        have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
        have hfactor : ((m : ℝ) * (1 - 4 * δ - 4 * ε) - 1) ^ 2
            = (m : ℝ) ^ 2 * (1 - 4 * δ - 4 * ε - 1 / (m : ℝ)) ^ 2 := by
          field_simp
          ring
        rw [hfactor] at hsq1
        have h8 : (m : ℝ) ^ 2 * (1 - 4 * δ - 4 * ε - 1 / (m : ℝ)) ^ 2
            ≤ (m : ℝ) ^ 2 * (24 * ε + 32 * δ) := by
          have heq : 8 * (m : ℝ) ^ 2 * (3 * ε + 4 * δ)
              = (m : ℝ) ^ 2 * (24 * ε + 32 * δ) := by ring
          linarith [hsq1, heq]
        exact (mul_le_mul_left hm2).mp h8
      have hquad : 16 * δ ^ 2 - 40 * δ + 1 ≤ 32 * ε + 2 / (m : ℝ) := by
        have hexp : (1 - 4 * δ - 4 * ε - 1 / (m : ℝ)) ^ 2
            = 1 + 16 * δ ^ 2 + 16 * ε ^ 2 + (1 / (m : ℝ)) ^ 2 - 8 * δ - 8 * ε
              - 2 / (m : ℝ) + 32 * δ * ε + 8 * δ / (m : ℝ) + 8 * ε / (m : ℝ) := by
          ring
        rw [hexp] at hquad0
        nlinarith [sq_nonneg ε, sq_nonneg (1 / (m : ℝ)),
          mul_nonneg hδ0 hε0, mul_nonneg hδ0 hm1, mul_nonneg hε0 hm1]
      have hr2 : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS0
      have hfactor : 16 * δ ^ 2 - 40 * δ + 1 - 32 * ε - 2 / (m : ℝ)
          = 16 * (δ - (5 - Real.sqrt S) / 4) * (δ - (5 + Real.sqrt S) / 4) := by
        have hexp : (δ - (5 - Real.sqrt S) / 4) * (δ - (5 + Real.sqrt S) / 4)
            = δ ^ 2 - (5 / 2) * δ + (25 - (Real.sqrt S) ^ 2) / 16 := by ring
        rw [hexp, hr2, hS]
        ring
      by_contra hlt
      push_neg at hlt
      have h1 : δ - (5 - Real.sqrt S) / 4 < 0 := by linarith
      have h2 : δ - (5 + Real.sqrt S) / 4 < 0 := by
        have hnn := Real.sqrt_nonneg S
        linarith
      have h3 : (0 : ℝ) < (δ - (5 - Real.sqrt S) / 4)
          * (δ - (5 + Real.sqrt S) / 4) :=
        mul_pos_of_neg_of_neg h1 h2
      have h4 : (0 : ℝ) < 16 * δ ^ 2 - 40 * δ + 1 - 32 * ε - 2 / (m : ℝ) := by
        rw [hfactor]
        exact mul_pos (by norm_num) h3
      linarith [hquad, h4]

/-- `√24 = 2√6`, so the limiting floor `(5 - √24) / 4` is `(5 - 2√6) / 4`. -/
theorem sqrt24_eq : Real.sqrt 24 = 2 * Real.sqrt 6 := by
  rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Numerical value of the limiting floor: `0.02525 < (5 - 2√6)/4 < 0.02526`,
i.e. `2.5255…%`, which rounds to **2.53%**. -/
theorem deletion_floor_bounds :
    (0.02525 : ℝ) < (5 - 2 * Real.sqrt 6) / 4
      ∧ (5 - 2 * Real.sqrt 6) / 4 < 0.02526 := by
  have h1 : Real.sqrt 6 < 2.44949 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2.44949)]
    norm_num
  have h2 : (2.44948 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2.44948)]
    norm_num
  constructor <;> linarith [h1, h2]

#print axioms upper_wrap_geometry
#print axioms lower_wrap_geometry
#print axioms upper_orbit_sum
#print axioms lower_orbit_sum
#print axioms card_filter_lt_le
#print axioms sum_card_filter_eq
#print axioms sum_Icc_one_id
#print axioms grid_sum_ge
#print axioms sum_ge_of_threshold_count
#print axioms integrated_squared_bound
#print axioms asymptotic_floor
#print axioms sqrt24_eq
#print axioms deletion_floor_bounds

end InsertionRigidity

module
public import GridHarmonics
public import SharpCoverage

@[expose] public section

namespace Erdos156MomentDeficit
open scoped BigOperators
variable {α : Type*}

/-- Two actual finite probability laws, with all harmonic and TV interfaces
discharged. Source support is unrestricted; the grid must have N≥2. -/
theorem signed_grid_harmonic_separation
    (s : Finset α) (w f : α → ℚ) (N : ℕ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hmass : ∑ a ∈ s, w a = 1)
    (hN : 2 ≤ N) :
    (1 / 35 : ℚ) < totalVariation (comparisonSupport s f N)
      (signedWeight s w f) (gridLaw N) := by
  let T := comparisonSupport s f N
  let p := signedWeight s w f
  let q := gridLaw N
  let A := fun t : ℝ ↦ complexExpect s w (fun a ↦ fourierPhase t (f a))
  let P := fun t : ℝ ↦ complexExpect T p (fourierPhase t)
  let Q := fun t : ℝ ↦ complexExpect T q (fourierPhase t)
  have hTs : signedSupport s f ⊆ T := Finset.subset_union_left
  have hTg : (Finset.range N).image (gridPoint N) ⊆ T := Finset.subset_union_right
  have hfactor : ∀ t, ‖P t‖ = ‖A t‖ ^ 3 := signed_fourier_norm_cube s w f T hTs
  have hfirst : (7 / 11 : ℝ) ≤ ‖Q Real.pi‖ := grid_fourier_first_lower N T hTg (by omega)
  have hsecond : Q (2 * Real.pi) = 0 := grid_fourier_second_zero N T hTg hN
  by_contra hbad
  have htv : (totalVariation T p q : ℝ) ≤ 1 / 35 := by
    exact_mod_cast (le_of_not_gt hbad : totalVariation T p q ≤ 1 / 35)
  have hclose (t : ℝ) : ‖P t - Q t‖ ≤ (2 / 35 : ℝ) := by
    have h := complexExpect_sub_le_two_tv T p q (fourierPhase t)
      (fun a _ ↦ (fourierPhase_norm t a).le)
    dsimp [P, Q]
    linarith only [h, htv]
  have hnorm1 : (223 / 385 : ℝ) ≤ ‖A Real.pi‖ ^ 3 := by
    have h := norm_sub_norm_le (Q Real.pi) (P Real.pi)
    rw [norm_sub_rev] at h
    rw [hfactor] at h
    linarith only [h, hfirst, hclose Real.pi]
  have hnorm2 : ‖A (2 * Real.pi)‖ ^ 3 ≤ 2 / 35 := by
    have h := hclose (2 * Real.pi)
    rw [hsecond, sub_zero, hfactor] at h
    exact h
  apply harmonic_scalar_gap (‖A Real.pi‖ ^ 2) (‖A (2 * Real.pi)‖ ^ 2)
    (sq_nonneg _) (sq_nonneg _)
  · have h := mul_le_mul hnorm1 hnorm1 (by norm_num : (0 : ℝ) ≤ 223 / 385)
      (by positivity : 0 ≤ ‖A Real.pi‖ ^ 3)
    nlinarith only [h]
  · have h := mul_le_mul hnorm2 hnorm2 (by positivity : 0 ≤ ‖A (2 * Real.pi)‖ ^ 3)
      (by norm_num : (0 : ℝ) ≤ 2 / 35)
    nlinarith only [h]
  · intro ha
    have h := complex_harmonic_link s w (fun a ↦ fourierPhase Real.pi (f a))
      hw hmass (fun a _ ↦ fourierPhase_norm Real.pi (f a)) ha
    simpa only [A, fourierPhase_double] using h

end Erdos156MomentDeficit

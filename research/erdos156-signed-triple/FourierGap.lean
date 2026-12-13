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

/-- Unconditional finite Fourier covering deficit with the sharp exception budget. -/
theorem maximalStrongSidon_fourier_finite_gap
    (N : ℕ) (A : Finset ℤ)
    (hN : 2 ≤ N) (hA : MaximalStrongSidon (N : ℤ) A) :
    70 * ((N : ℚ) - ((A.card : ℚ) ^ 2 + ((A.card.choose 2 : ℕ) : ℚ))) <
      34 * max (2 * (N : ℚ)) ((A.card : ℚ) ^ 3) := by
  have hNpos : 0 < N := by omega
  have hcard : 0 < A.card := maximal_card_pos hNpos hA
  have hAne : A.Nonempty := Finset.card_pos.mp hcard
  let f := normalizedInt N
  let w := uniformWeight A
  let T := comparisonSupport A f N
  let G : Finset ℤ := Finset.Icc 1 (N : ℤ) \ sharpExceptions A
  let good : Finset ℚ := G.image f
  let p := signedWeight A w f
  let q := gridLaw N
  let M : ℚ := max (2 * (N : ℚ)) ((A.card : ℚ) ^ 3)
  have hn : (0 : ℚ) < N := by exact_mod_cast hNpos
  have hm : (0 : ℚ) < A.card := by exact_mod_cast hcard
  have hm3 : (0 : ℚ) < (A.card : ℚ) ^ 3 := pow_pos hm 3
  have hMleft : 2 * (N : ℚ) ≤ M := le_max_left _ _
  have hMright : (A.card : ℚ) ^ 3 ≤ M := le_max_right _ _
  have hMpos : 0 < M := by linarith only [hn, hMleft]
  have hTs : signedSupport A f ⊆ T := Finset.subset_union_left
  have hTg : (Finset.range N).image (gridPoint N) ⊆ T := Finset.subset_union_right
  have hw : ∀ a ∈ A, 0 ≤ w a := fun a _ ↦ uniformWeight_nonneg A a
  have hmass : ∑ a ∈ A, w a = 1 := uniformWeight_mass A hAne
  have hp : ∀ y ∈ T, 0 ≤ p y := fun y _ ↦ signedWeight_nonneg A w f hw y
  have hq : ∀ y ∈ T, 0 ≤ q y := fun y _ ↦ gridLaw_nonneg N y
  have hpMass : ∑ y ∈ T, p y = 1 := signedWeight_mass_on A w f T hTs hmass
  have hqMass : ∑ y ∈ T, q y = 1 := gridLaw_mass_on N T hTg hNpos
  have hsep : (1 / 35 : ℚ) < totalVariation T p q :=
    signed_grid_harmonic_separation A w f N hw hmass hN
  have hgoodT : good ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hTg (normalizedInt_mem_grid_image N x (Finset.mem_sdiff.mp hx).1)
  have hgp : (2 : ℚ) / M ≤ 2 / (A.card : ℚ) ^ 3 := by
    apply (div_le_div_iff₀ hMpos hm3).mpr
    nlinarith only [hMright]
  have hgq : (2 : ℚ) / M ≤ 1 / (N : ℚ) := by
    apply (div_le_div_iff₀ hMpos hn).mpr
    nlinarith only [hMleft]
  have hgood : ∀ y ∈ good, 2 / M ≤ p y ∧ 2 / M ≤ q y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxE⟩
    constructor
    · exact hgp.trans (sharp_normalized_mass_lower hNpos hA hxN hxE)
    · exact hgq.trans (gridLaw_atom_lower N (normalizedInt N x)
        (normalizedInt_mem_grid_image N x hxN))
  have htv := tv_le_one_sub_card_mul_min T good p q (2 / M) (2 / M)
    hgoodT hp hq hpMass hqMass hgood
  simp only [min_self] at htv
  have hcredit : (good.card : ℚ) * (2 / M) < 34 / 35 := by
    linarith only [hsep, htv]
  have hpaid := mul_lt_mul_of_pos_right hcredit hMpos
  have hcancel : (2 / M) * M = (2 : ℚ) := div_mul_cancel₀ 2 hMpos.ne'
  rw [mul_assoc, hcancel] at hpaid
  have hpaid' : 70 * (good.card : ℚ) < 34 * M := by
    nlinarith only [hpaid]
  have hgcard : good.card = G.card := by
    exact Finset.card_image_of_injective G (normalizedInt_injective N hNpos)
  have hinterval : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
    simp [Int.card_Icc]
  have hcount := card_sdiff_sharp (Finset.Icc 1 (N : ℤ)) A
  rw [hinterval] at hcount
  have hcountQ : (N : ℚ) ≤ (G.card : ℚ) + ((A.card : ℚ) ^ 2 + ((A.card.choose 2 : ℕ) : ℚ)) := by
    exact_mod_cast hcount
  rw [← hgcard] at hcountQ
  have hfinal :
      70 * ((N : ℚ) - ((A.card : ℚ) ^ 2 + ((A.card.choose 2 : ℕ) : ℚ))) < 34 * M := by
    nlinarith only [hpaid', hcountQ]
  exact hfinal


end Erdos156MomentDeficit

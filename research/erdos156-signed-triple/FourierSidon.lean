module

public import FourierGap

@[expose] public section

namespace Erdos156MomentDeficit

open scoped BigOperators

/-- Finite #156 variant: a two-harmonic deficit in the cubic covering coefficient.
Every hypothesis is structural; no moment, density, or analytic hypothesis remains. -/
theorem maximalStrongSidon_fourier_gap
    (N : ℕ) (A : Finset ℤ)
    (hN : 2 ≤ N) (hA : MaximalStrongSidon (N : ℤ) A) :
    35 * ((N : ℚ) - 2 * (A.card : ℚ) ^ 2) <
      17 * max (2 * (N : ℚ)) ((A.card : ℚ) ^ 3) := by
  have hNpos : 0 < N := by omega
  have hcard : 0 < A.card := maximal_card_pos hNpos hA
  have hAne : A.Nonempty := Finset.card_pos.mp hcard
  let f := normalizedInt N
  let w := uniformWeight A
  let T := comparisonSupport A f N
  let G : Finset ℤ := Finset.Icc 1 (N : ℤ) \ coverageExceptions A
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
    signed_grid_tv_fourier A w f N hw hmass hN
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
    · exact hgp.trans (normalized_signed_mass_lower hNpos hA hxN hxE)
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
  have hpaid' : 35 * (good.card : ℚ) < 17 * M := by
    nlinarith only [hpaid]
  have hgcard : good.card = G.card := by
    exact Finset.card_image_of_injective G (normalizedInt_injective N hNpos)
  have hinterval : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
    simp [Int.card_Icc]
  have hcount := card_sdiff_coverage (Finset.Icc 1 (N : ℤ)) A
  rw [hinterval] at hcount
  have hcountQ : (N : ℚ) ≤ (G.card : ℚ) + 2 * (A.card : ℚ) ^ 2 := by
    exact_mod_cast hcount
  rw [← hgcard] at hcountQ
  have hfinal :
      35 * ((N : ℚ) - 2 * (A.card : ℚ) ^ 2) < 17 * M := by
    nlinarith only [hpaid', hcountQ]
  exact hfinal

end Erdos156MomentDeficit

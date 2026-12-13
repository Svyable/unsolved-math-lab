module
public import SidonGap

@[expose] public section

namespace Erdos156MomentDeficit

open scoped BigOperators

/-- Only one orientation of unequal midpoint pairs is needed. -/
def orderedMidpointPairs (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A.product A).filter fun p ↦ p.1 < p.2

def sharpMidpoints (A : Finset ℤ) : Finset ℤ :=
  (orderedMidpointPairs A).image fun p ↦ (p.1 + p.2) / 2

def sharpExceptions (A : Finset ℤ) : Finset ℤ :=
  diagonalExceptions A ∪ sharpMidpoints A

theorem card_sharpMidpoints_le (A : Finset ℤ) :
    (sharpMidpoints A).card ≤ A.card.choose 2 := by
  calc
    _ ≤ (orderedMidpointPairs A).card := Finset.card_image_le
    _ = A.card.choose 2 := Finset.card_product_filter_lt (s := A)

theorem card_sharpExceptions_le (A : Finset ℤ) :
    (sharpExceptions A).card ≤ A.card ^ 2 + A.card.choose 2 := by
  have hd : (diagonalExceptions A).card ≤ A.card ^ 2 := by
    calc
      _ ≤ (A.product A).card := Finset.card_image_le
      _ = _ := by
        change (A ×ˢ A).card = A.card ^ 2
        rw [Finset.card_product, pow_two]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hd (card_sharpMidpoints_le A))

theorem sharp_distinctTriple {N x : ℤ} {A : Finset ℤ}
    (hA : MaximalStrongSidon N A) (hxN : x ∈ Finset.Icc 1 N)
    (hxE : x ∉ sharpExceptions A) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, b ≠ c ∧ x + a = b + c := by
  have hx : x ∉ A := by
    intro ha
    exact hxE (Finset.mem_union_left _ (subset_diagonalExceptions A ha))
  rcases insertionCollision hA.1 (hA.2.2 x hxN hx) with htriple | hmid
  · obtain ⟨a, ha, b, hb, c, hc, heq⟩ := htriple
    refine ⟨a, ha, b, hb, c, hc, ?_, heq⟩
    intro hbc
    apply hxE
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    exact ⟨(b, a), Finset.mem_product.mpr ⟨hb, ha⟩, by dsimp; omega⟩
  · obtain ⟨b, hb, c, hc, heq⟩ := hmid
    exfalso
    rcases lt_trichotomy b c with hlt | he | hgt
    · apply hxE
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨(b,c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,hc⟩,hlt⟩,
        by dsimp; omega⟩
    · have hxb : x = b := by omega
      exact hx (hxb.symm ▸ hb)
    · apply hxE
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨(c,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc,hb⟩,hgt⟩,
        by dsimp; omega⟩

theorem sharp_two_le_card {N x : ℤ} {A : Finset ℤ}
    (hA : MaximalStrongSidon N A) (hxN : x ∈ Finset.Icc 1 N)
    (hxE : x ∉ sharpExceptions A) :
    2 ≤ (representationTriples A x).card := by
  obtain ⟨a, ha, b, hb, c, hc, hbc, heq⟩ := sharp_distinctTriple hA hxN hxE
  have h1 : (b,c,a) ∈ representationTriples A x :=
    mem_representationTriples.mpr ⟨hb,hc,ha,by omega⟩
  have h2 : (c,b,a) ∈ representationTriples A x :=
    mem_representationTriples.mpr ⟨hc,hb,ha,by omega⟩
  have hne : (b,c,a) ≠ (c,b,a) := fun h ↦ hbc (congrArg Prod.fst h)
  exact Finset.one_lt_card.mpr ⟨_,h1,_,h2,hne⟩

theorem sharp_normalized_mass_lower {N : ℕ} {A : Finset ℤ} {x : ℤ}
    (hN : 0 < N) (hA : MaximalStrongSidon (N : ℤ) A)
    (hxN : x ∈ Finset.Icc 1 (N : ℤ)) (hxE : x ∉ sharpExceptions A) :
    2 / (A.card : ℚ) ^ 3 ≤
      signedWeight A (uniformWeight A) (normalizedInt N) (normalizedInt N x) := by
  rw [normalized_signed_mass_eq N hN A x]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) 3)
  exact_mod_cast sharp_two_le_card hA hxN hxE

theorem card_sdiff_sharp (S A : Finset ℤ) :
    S.card ≤ (S \ sharpExceptions A).card + (A.card ^ 2 + A.card.choose 2) := by
  have hs : S ⊆ (S \ sharpExceptions A) ∪ sharpExceptions A := by
    intro x hx
    by_cases h : x ∈ sharpExceptions A
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  calc
    _ ≤ ((S \ sharpExceptions A) ∪ sharpExceptions A).card := Finset.card_le_card hs
    _ ≤ (S \ sharpExceptions A).card + (sharpExceptions A).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (card_sharpExceptions_le A) _

/-- The actual signed law uses only the sharper exception budget. -/
theorem maximalStrongSidon_sharp_finite_gap
    (N : ℕ) (A : Finset ℤ)
    (hN : 100 ≤ N) (hA : MaximalStrongSidon (N : ℤ) A) :
    2400 * ((N : ℚ) - ((A.card : ℚ) ^ 2 + ((A.card.choose 2 : ℕ) : ℚ))) <
      1199 * max (2 * (N : ℚ)) ((A.card : ℚ) ^ 3) := by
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
  have hf : ∀ a ∈ A, 0 ≤ f a ∧ f a ≤ 1 :=
    normalizedInt_bounds hNpos hA.2.1
  have hp : ∀ y ∈ T, 0 ≤ p y := fun y _ ↦ signedWeight_nonneg A w f hw y
  have hq : ∀ y ∈ T, 0 ≤ q y := fun y _ ↦ gridLaw_nonneg N y
  have hpMass : ∑ y ∈ T, p y = 1 := signedWeight_mass_on A w f T hTs hmass
  have hqMass : ∑ y ∈ T, q y = 1 := gridLaw_mass_on N T hTg hNpos
  have hsep : (1 / 1200 : ℚ) < totalVariation T p q :=
    signed_grid_tv_separation A w f N hw hmass hf hN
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
  have hcredit : (good.card : ℚ) * (2 / M) < 1199 / 1200 := by
    linarith only [hsep, htv]
  have hpaid := mul_lt_mul_of_pos_right hcredit hMpos
  have hcancel : (2 / M) * M = (2 : ℚ) := div_mul_cancel₀ 2 hMpos.ne'
  rw [mul_assoc, hcancel] at hpaid
  have hpaid' : 2400 * (good.card : ℚ) < 1199 * M := by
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
      2400 * ((N : ℚ) - ((A.card : ℚ) ^ 2 + ((A.card.choose 2 : ℕ) : ℚ))) < 1199 * M := by
    nlinarith only [hpaid', hcountQ]
  exact hfinal


end Erdos156MomentDeficit

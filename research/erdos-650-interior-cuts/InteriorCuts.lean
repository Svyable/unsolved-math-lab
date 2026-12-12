import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

namespace Erdos650.InteriorCuts

def crossing (t a : ℤ) : ℤ × ℤ :=
  (t - t % a, t - t % a + a)

theorem crossing_spec {t a : ℤ} (ha : 0 < a) :
    a ∣ (crossing t a).1 ∧ a ∣ (crossing t a).2 ∧
    t - a < (crossing t a).1 ∧ (crossing t a).1 ≤ t ∧
    t < (crossing t a).2 ∧ (crossing t a).2 ≤ t + a := by
  have h₀ := Int.emod_nonneg t (ne_of_gt ha)
  have h₁ := Int.emod_lt_of_pos t ha
  have h₂ := Int.emod_add_mul_ediv t a
  have h₃ : a ∣ t - t % a := by
    refine ⟨t / a, ?_⟩
    omega
  have h₄ : a ∣ t - t % a + a := by
    refine ⟨t / a + 1, ?_⟩
    rw [Int.mul_add, Int.mul_one]
    omega
  refine ⟨h₃, h₄, ?_⟩
  unfold crossing
  omega

theorem crossing_injective (t : ℤ) : Function.Injective (crossing t) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [crossing] at h₁ h₂
  omega

/-- Every certified stride consumes a distinct left-right pair at this cut. -/
theorem count_closed_right (S A : Finset ℤ) (b t c : ℤ)
    (hA : ∀ a ∈ S, ∀ z : ℤ, b < z → z ≤ c → a ∣ z → z ∈ A) :
    (S.filter (fun a => 0 < a ∧ a ≤ t - b ∧ a ≤ c - t)).card ≤
      (A.filter (fun z => b < z ∧ z ≤ t)).card *
      (A.filter (fun z => t < z ∧ z ≤ c)).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (crossing t)
  · intro a ha
    obtain ⟨haS,hpos,hleft,hright⟩ := Finset.mem_filter.mp ha
    obtain ⟨hl,hr,hl₁,hl₂,hr₁,hr₂⟩ := crossing_spec (t := t) hpos
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hA a haS _ (by omega) (by omega) hl, by omega, hl₂⟩,
       Finset.mem_filter.mpr ⟨hA a haS _ (by omega) (by omega) hr, hr₁, by omega⟩⟩
  · exact (crossing_injective t).injOn

/-- With a strict right edge the exact pair still works under strict slack. -/
theorem count_open_right (S A : Finset ℤ) (b t c : ℤ)
    (hA : ∀ a ∈ S, ∀ z : ℤ, b < z → z < c → a ∣ z → z ∈ A) :
    (S.filter (fun a => 0 < a ∧ a ≤ t - b ∧ a < c - t)).card ≤
      (A.filter (fun z => b < z ∧ z ≤ t)).card *
      (A.filter (fun z => t < z ∧ z < c)).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (crossing t)
  · intro a ha
    obtain ⟨haS,hpos,hleft,hright⟩ := Finset.mem_filter.mp ha
    obtain ⟨hl,hr,hl₁,hl₂,hr₁,hr₂⟩ := crossing_spec (t := t) hpos
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hA a haS _ (by omega) (by omega) hl, by omega, hl₂⟩,
       Finset.mem_filter.mpr ⟨hA a haS _ (by omega) (by omega) hr, hr₁, by omega⟩⟩
  · exact (crossing_injective t).injOn

theorem open_endpoint_sharp :
    (crossing 1 1).2 = 2 ∧
    (({1} : Finset ℤ).filter (fun a => 0 < a ∧ a ≤ 1 ∧ a ≤ 2 - 1)).card = 1 ∧
    (({1} : Finset ℤ).filter (fun z => 1 < z ∧ z < 2)).card = 0 := by
  unfold crossing
  decide

end Erdos650.InteriorCuts

#print axioms Erdos650.InteriorCuts.crossing_spec
#print axioms Erdos650.InteriorCuts.crossing_injective
#print axioms Erdos650.InteriorCuts.count_closed_right
#print axioms Erdos650.InteriorCuts.count_open_right
#print axioms Erdos650.InteriorCuts.open_endpoint_sharp

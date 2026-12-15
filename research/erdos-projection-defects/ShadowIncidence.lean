import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option warningAsError true
set_option maxHeartbeats 2000000

open scoped BigOperators
namespace Erdos644.ShadowIncidence
variable {E V : Type*} [DecidableEq E]

/-- Local large stars force a global incidence moment. -/
theorem shadow_moment (F : Finset E) (vertices : Finset V) (star : V → Finset E)
    (p r : ℕ) (hrp : r ≤ p) (hp : p ≤ F.card)
    (hstar : ∀ v ∈ vertices, star v ⊆ F)
    (hlocal : ∀ T ⊆ F, T.card = p →
      ∃ v ∈ vertices, r ≤ (T ∩ star v).card) :
    Nat.choose F.card r ≤ Nat.choose p r *
      ∑ v ∈ vertices, Nat.choose (star v).card r := by
  classical
  let supersets := fun U : Finset E => (F.powersetCard p).filter (U ⊆ ·)
  have hcover : F.powersetCard p ⊆ vertices.biUnion
      (fun v => ((star v).powersetCard r).biUnion supersets) := by
    intro T hT
    obtain ⟨hTF, hTp⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨v, hv, hrv⟩ := hlocal T hTF hTp
    obtain ⟨U, hU, hUr⟩ := Finset.exists_subset_card_eq hrv
    apply Finset.mem_biUnion.mpr
    refine ⟨v, hv, Finset.mem_biUnion.mpr ⟨U, ?_, ?_⟩⟩
    · exact Finset.mem_powersetCard.mpr ⟨hU.trans Finset.inter_subset_right, hUr⟩
    · exact Finset.mem_filter.mpr ⟨hT, hU.trans Finset.inter_subset_left⟩
  have hsup (v : V) (hv : v ∈ vertices) (U : Finset E)
      (hU : U ∈ (star v).powersetCard r) :
      (supersets U).card = Nat.choose (F.card - r) (p - r) := by
    obtain ⟨hUstar, hUr⟩ := Finset.mem_powersetCard.mp hU
    dsimp [supersets]
    rw [Finset.card_filter_powersetCard_subset U F p
      (hUstar.trans (hstar v hv)) (by omega), hUr]
  have hraw : Nat.choose F.card p ≤
      (∑ v ∈ vertices, Nat.choose (star v).card r) *
        Nat.choose (F.card - r) (p - r) := by
    calc
      Nat.choose F.card p = (F.powersetCard p).card :=
        (Finset.card_powersetCard p F).symm
      _ ≤ (vertices.biUnion
          (fun v => ((star v).powersetCard r).biUnion supersets)).card :=
        Finset.card_le_card hcover
      _ ≤ ∑ v ∈ vertices, (((star v).powersetCard r).biUnion supersets).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ v ∈ vertices, ∑ U ∈ (star v).powersetCard r, (supersets U).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ = ∑ v ∈ vertices, Nat.choose (star v).card r *
          Nat.choose (F.card - r) (p - r) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.sum_congr rfl (fun U hU => hsup v hv U hU)]
        simp
      _ = _ := (Finset.sum_mul ..).symm
  have hpos : 0 < Nat.choose (F.card - r) (p - r) :=
    Nat.choose_pos (Nat.sub_le_sub_right hp r)
  have hmul : Nat.choose F.card p * Nat.choose p r =
      Nat.choose F.card r * Nat.choose (F.card - r) (p - r) :=
    Nat.choose_mul hrp
  apply Nat.le_of_mul_le_mul_right (c := Nat.choose (F.card - r) (p - r)) ?_ hpos
  calc
    Nat.choose F.card r * Nat.choose (F.card - r) (p - r) =
        Nat.choose F.card p * Nat.choose p r := hmul.symm
    _ ≤ ((∑ v ∈ vertices, Nat.choose (star v).card r) *
        Nat.choose (F.card - r) (p - r)) * Nat.choose p r :=
      Nat.mul_le_mul_right _ hraw
    _ = _ := by ac_rfl

/-- Seven labels covered by two stars have four in one star. -/
theorem four_of_pair_cover (T A B : Finset E) (hcard : T.card = 7)
    (hcover : T ⊆ A ∪ B) :
    4 ≤ (T ∩ A).card ∨ 4 ≤ (T ∩ B).card := by
  have hsubset : T ⊆ (T ∩ A) ∪ (T ∩ B) := by
    intro e he
    rcases Finset.mem_union.mp (hcover he) with hA | hB
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he, hA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he, hB⟩)
  have h := (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)
  omega

/-- Exact-seven local covers imply a fourth-moment obstruction. -/
theorem p7_fourth_moment (F : Finset E) (vertices : Finset V)
    (star : V → Finset E) (hm : 7 ≤ F.card)
    (hstar : ∀ v ∈ vertices, star v ⊆ F)
    (hP7 : ∀ T ⊆ F, T.card = 7 →
      ∃ v ∈ vertices, ∃ w ∈ vertices, T ⊆ star v ∪ star w) :
    Nat.choose F.card 4 ≤ 35 * ∑ v ∈ vertices, Nat.choose (star v).card 4 := by
  have hlocal : ∀ T ⊆ F, T.card = 7 →
      ∃ v ∈ vertices, 4 ≤ (T ∩ star v).card := by
    intro T hTF hT7
    obtain ⟨v, hv, w, hw, hcov⟩ := hP7 T hTF hT7
    rcases four_of_pair_cover T (star v) (star w) hT7 hcov with h | h
    · exact ⟨v, hv, h⟩
    · exact ⟨w, hw, h⟩
  exact shadow_moment F vertices star 7 4 (by decide) hm hstar hlocal

/-- Exact degree and total-incidence consequence. -/
theorem p7_incidence_bound (F : Finset E) (vertices : Finset V)
    (star : V → Finset E) (k Δ : ℕ) (hm : 7 ≤ F.card)
    (hstar : ∀ v ∈ vertices, star v ⊆ F)
    (hP7 : ∀ T ⊆ F, T.card = 7 →
      ∃ v ∈ vertices, ∃ w ∈ vertices, T ⊆ star v ∪ star w)
    (hdeg : ∀ v ∈ vertices, (star v).card ≤ Δ)
    (hinc : (∑ v ∈ vertices, (star v).card) ≤ F.card * k) :
    (F.card - 1) * (F.card - 2) * (F.card - 3) ≤
      35 * k * (Δ - 1) * (Δ - 2) * (Δ - 3) := by
  have hmoment := p7_fourth_moment F vertices star hm hstar hP7
  have hsplit (d : ℕ) : Nat.choose d 4 * 4 = d * Nat.choose (d - 1) 3 := by
    simpa using (Nat.choose_mul (n := d) (k := 4) (s := 1) (by decide))
  have hsum : (∑ v ∈ vertices, Nat.choose (star v).card 4) * 4 ≤
      (F.card * k) * Nat.choose (Δ - 1) 3 := by
    calc
      _ = ∑ v ∈ vertices, (star v).card * Nat.choose ((star v).card - 1) 3 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun v _ => hsplit (star v).card)
      _ ≤ ∑ v ∈ vertices, (star v).card * Nat.choose (Δ - 1) 3 := by
        apply Finset.sum_le_sum
        intro v hv
        exact Nat.mul_le_mul_left _ (Nat.choose_le_choose 3 (Nat.sub_le_sub_right (hdeg v hv) 1))
      _ = (∑ v ∈ vertices, (star v).card) * Nat.choose (Δ - 1) 3 :=
        (Finset.sum_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hinc
  have hfour (n : ℕ) : Nat.choose n 4 * 24 = n * (n - 1) * (n - 2) * (n - 3) := by
    simpa [Nat.descFactorial, Nat.factorial, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc] using (Nat.descFactorial_eq_factorial_mul_choose n 4).symm
  have hthree (n : ℕ) : Nat.choose (n - 1) 3 * 6 = (n - 1) * (n - 2) * (n - 3) := by
    simpa [Nat.descFactorial, Nat.factorial, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc, Nat.sub_sub] using (Nat.descFactorial_eq_factorial_mul_choose (n - 1) 3).symm
  have hm4 : Nat.choose F.card 4 * 4 ≤
      35 * ((F.card * k) * Nat.choose (Δ - 1) 3) := by
    calc
      _ ≤ (35 * ∑ v ∈ vertices, Nat.choose (star v).card 4) * 4 :=
        Nat.mul_le_mul_right 4 hmoment
      _ = 35 * ((∑ v ∈ vertices, Nat.choose (star v).card 4) * 4) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left 35 hsum
  have hmul : F.card * ((F.card - 1) * (F.card - 2) * (F.card - 3)) ≤
      F.card * (35 * k * (Δ - 1) * (Δ - 2) * (Δ - 3)) := by
    calc
      _ = F.card * (F.card - 1) * (F.card - 2) * (F.card - 3) := by ac_rfl
      _ = Nat.choose F.card 4 * 24 := (hfour F.card).symm
      _ = (Nat.choose F.card 4 * 4) * 6 := by simp only [Nat.mul_assoc]
      _ ≤ (35 * ((F.card * k) * Nat.choose (Δ - 1) 3)) * 6 :=
        Nat.mul_le_mul_right 6 hm4
      _ = F.card * (35 * k * (Nat.choose (Δ - 1) 3 * 6)) := by ac_rfl
      _ = _ := by rw [hthree]; ac_rfl
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- The seven-edge guard is necessary under the exact-seven convention. -/
theorem seven_guard_needed :
    (∀ T : Finset ℕ, T ⊆ Finset.range 6 → T.card = 7 →
      ∃ v ∈ Finset.range 6, ∃ w ∈ Finset.range 6,
        T ⊆ ({v} : Finset ℕ) ∪ {w}) ∧
    35 * (∑ v ∈ Finset.range 6, Nat.choose ({v} : Finset ℕ).card 4) <
      Nat.choose (Finset.range 6).card 4 := by
  constructor
  · intro T hT h7
    have h := Finset.card_le_card hT
    simp only [Finset.card_range] at h
    omega
  · decide


/-- A simple rank-two family: four edges use the first center, three the
second center, and each edge also has its own private vertex. -/
def sharpStar (v : ℕ) : Finset ℕ :=
  if v = 0 then Finset.range 4
  else if v = 1 then Finset.range 7 \ Finset.range 4
  else {v - 2}

theorem sharp_stars_supported :
    ∀ v ∈ Finset.range 9, sharpStar v ⊆ Finset.range 7 := by decide

theorem sharp_rank_two :
    ∀ e ∈ Finset.range 7,
      ((Finset.range 9).filter (fun v => e ∈ sharpStar v)).card = 2 := by decide

theorem sharp_pair_cover :
    ∀ T : Finset ℕ, T ⊆ Finset.range 7 → T.card = 7 →
      ∃ v ∈ Finset.range 9, ∃ w ∈ Finset.range 9,
        T ⊆ sharpStar v ∪ sharpStar w := by
  intro T hT _
  refine ⟨0, by decide, 1, by decide, hT.trans ?_⟩
  decide

theorem coefficient_35_sharp :
    Nat.choose (Finset.range 7).card 4 =
      35 * (∑ v ∈ Finset.range 9, Nat.choose (sharpStar v).card 4) ∧
    34 * (∑ v ∈ Finset.range 9, Nat.choose (sharpStar v).card 4) <
      Nat.choose (Finset.range 7).card 4 := by decide

#print axioms sharp_stars_supported
#print axioms sharp_rank_two
#print axioms sharp_pair_cover
#print axioms coefficient_35_sharp

#print axioms shadow_moment
#print axioms four_of_pair_cover
#print axioms p7_fourth_moment
#print axioms p7_incidence_bound
#print axioms seven_guard_needed
end Erdos644.ShadowIncidence

import Incidence
import RepairGeometry
import ScalarRepair
import WeightMoments
import Mathlib.Data.Finset.Max

/-!
# Finite coprime overlap repair

Status: candidate full integration; exact-head compilation and axiom audit required.
The only budget is on the denominators at most sqrt(N). Every combinatorial
and arithmetic input is derived in the imported modules; there is no analytic
or asymptotic hypothesis. No claim about prime-tail rigidity is made.
-/

open scoped BigOperators

namespace Erdos783

theorem small_pair_product_bound (N : ℕ) (A : Finset ℕ) :
    ∀ U ∈ (small N A).powersetCard 2, (∏ a ∈ U, a) ≤ N := by
  intro U hU
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hU
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ small N A := hsub (by simp)
  have hb : b ∈ small N A := hsub (by simp)
  simpa [hab] using small_product_le (mem_small.mp ha).2 (mem_small.mp hb).2

theorem small_second_moment_le {N : ℕ} (A : Finset ℕ) (hN : 0 < N)
    (hpos : ∀ a ∈ A, 0 < a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hbudget : harmonic (small N A) ≤ 1) :
    reciprocalMoment (small N A) 2 ≤ 6 * defect N A := by
  classical
  have hTpos : ∀ a ∈ small N A, 0 < a := fun a ha => hpos a (small_subset N A ha)
  have hTcop : ((small N A : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
    intro a ha b hb hab
    exact hcop (small_subset N A ha) (small_subset N A hb) hab
  have hBon := moment_bonferroni_lower hN (small N A) hTpos hTcop
    (small_pair_product_bound N A)
  have he2 : 0 ≤ reciprocalMoment (small N A) 2 := by
    unfold reciprocalMoment
    apply Finset.sum_nonneg
    intro U _
    exact div_nonneg zero_le_one (Finset.prod_nonneg fun a _ => Nat.cast_nonneg a)
  have hthree : 3 * reciprocalMoment (small N A) 3 ≤
      harmonic (small N A) * reciprocalMoment (small N A) 2 := by
    simpa only [harmonic] using moment_three_le (small N A)
  have hthree' : 3 * reciprocalMoment (small N A) 3 ≤
      reciprocalMoment (small N A) 2 := by
    have h := mul_le_mul_of_nonneg_right hbudget he2
    nlinarith
  have hmono := defect_mono (N := N) (small_subset N A)
  linarith

/-- A literal separated subset exists with squared reciprocal deletion cost
at most eighteen times the actual normalized overlap defect. -/
theorem exists_separated_repair_sq_le {N : ℕ} (A : Finset ℕ) (hN : 0 < N)
    (hpos : ∀ a ∈ A, 0 < a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hbudget : harmonic (small N A) ≤ 1) :
    ∃ B : Finset ℕ, B ⊆ A ∧ separated N B ∧
      harmonic (A \ B) ^ 2 ≤ 18 * defect N A := by
  classical
  let T := small N A
  by_cases hT : T = ∅
  · refine ⟨large N A, large_subset N A, large_separated N A, ?_⟩
    rw [large_repair_cost]
    have hs : harmonic (small N A) = 0 := by
      change harmonic T = 0
      simp [hT, harmonic]
    rw [hs]
    nlinarith [defect_nonneg N A]
  · have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
    let d := T.min' hne
    have hd : d ∈ T := Finset.min'_mem T hne
    have hdS : d ∈ small N A := hd
    let w : ℝ := 1 / (d : ℝ)
    let r : ℝ := harmonic T - w
    let t : ℝ := harmonic (pivotConflicts N A d)
    have hw : 0 ≤ w := by dsimp [w]; positivity
    have hr : 0 ≤ r := by
      dsimp [r, w]
      rw [← harmonic_erase hd]
      exact harmonic_nonneg _
    have ht : 0 ≤ t := harmonic_nonneg _
    have hsum : w + r = harmonic T := by dsimp [r]; ring
    have hmax : ∀ a ∈ T, 1 / (a : ℝ) ≤ w := by
      intro a ha
      dsimp [w]
      apply one_div_le_one_div_of_le
      · exact_mod_cast hpos d (small_subset N A hdS)
      · exact_mod_cast (Finset.min'_le T a ha)
    have hconc : harmonic T * (harmonic T - w) ≤ 2 * reciprocalMoment T 2 := by
      simpa only [harmonic] using moment_concentration T w hmax
    have he2 : reciprocalMoment T 2 ≤ 6 * defect N A :=
      small_second_moment_le A hN hpos hcop hbudget
    have hsmall : (w + r) * r ≤ 12 * defect N A := by
      rw [hsum]
      dsimp [r]
      linarith
    have hstar : w * t ≤ 2 * defect N A := pivot_conflict_budget hN hpos hcop hdS
    have hbound := repair_sq_le_eighteen (defect N A) w r t hw hr ht hsmall hstar
    by_cases hchoose : w + r ≤ r + t
    · refine ⟨large N A, large_subset N A, large_separated N A, ?_⟩
      rw [large_repair_cost]
      change harmonic T ^ 2 ≤ 18 * defect N A
      rw [← hsum]
      simpa only [min_eq_left hchoose] using hbound
    · refine ⟨pivotRepair N A d, pivotRepair_subset (small_subset N A hdS),
        pivotRepair_separated N A d, ?_⟩
      rw [pivot_repair_cost hdS]
      change (r + t) ^ 2 ≤ 18 * defect N A
      simpa only [min_eq_right (le_of_lt (lt_of_not_ge hchoose))] using hbound

/-- The total-budget statement follows from the stronger local budget. -/
theorem exists_separated_repair_total_budget {N : ℕ} (A : Finset ℕ) (hN : 0 < N)
    (hpos : ∀ a ∈ A, 0 < a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hbudget : harmonic A ≤ 1) :
    ∃ B : Finset ℕ, B ⊆ A ∧ separated N B ∧
      harmonic (A \ B) ^ 2 ≤ 18 * defect N A := by
  exact exists_separated_repair_sq_le A hN hpos hcop
    (le_trans (harmonic_mono (small_subset N A)) hbudget)

end Erdos783

#print axioms Erdos783.small_pair_product_bound
#print axioms Erdos783.small_second_moment_le
#print axioms Erdos783.exists_separated_repair_sq_le
#print axioms Erdos783.exists_separated_repair_total_budget

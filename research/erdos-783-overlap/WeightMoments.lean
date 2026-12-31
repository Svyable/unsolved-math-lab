import Incidence

/-!
# Reciprocal moment estimates

Finite identities and inequalities for the actual reciprocal-moment definition
in Incidence.lean. These use no coprimality, interval, or positivity hypothesis:
the reciprocal of the natural number zero is zero in the real field.

The pair identity and the triple estimate are elementary symmetric-polynomial
facts. Their role here is to remove moment hypotheses from the finite arithmetic
overlap bridge; no novelty claim is made for these classical inequalities.
-/

open scoped BigOperators

namespace Erdos783

@[simp]
theorem reciprocalMoment_zero (A : Finset ℕ) :
    reciprocalMoment A 0 = 1 := by
  simp [reciprocalMoment]

@[simp]
theorem reciprocalMoment_empty_succ (j : ℕ) :
    reciprocalMoment ∅ (j + 1) = 0 := by
  have h : (∅ : Finset ℕ).powersetCard (j + 1) = ∅ := by
    apply Finset.powersetCard_eq_empty.mpr
    simp
  simp [reciprocalMoment, h]

/-- Split subsets according to whether they contain the inserted denominator. -/
theorem reciprocalMoment_insert {a : ℕ} {A : Finset ℕ}
    (ha : a ∉ A) (j : ℕ) :
    reciprocalMoment (insert a A) (j + 1) =
      reciprocalMoment A (j + 1) +
        (1 / (a : ℝ)) * reciprocalMoment A j := by
  classical
  have hdisj : Disjoint (A.powersetCard (j + 1))
      ((A.powersetCard j).image (insert a)) := by
    rw [Finset.disjoint_left]
    intro U hU hI
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hI
    exact ha ((Finset.mem_powersetCard.mp hU).1 (Finset.mem_insert_self _ _))
  unfold reciprocalMoment
  rw [Finset.powersetCard_succ_insert ha j, Finset.sum_union hdisj]
  congr 1
  rw [Finset.sum_image]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U hU
    have haU : a ∉ U := fun h => ha ((Finset.mem_powersetCard.mp hU).1 h)
    rw [Finset.prod_insert haU, one_div_mul_one_div]
  · intro U hU V hV hUV
    have haU : a ∉ U := fun h => ha ((Finset.mem_powersetCard.mp hU).1 h)
    have haV : a ∉ V := fun h => ha ((Finset.mem_powersetCard.mp hV).1 h)
    simpa only [Finset.erase_insert haU, Finset.erase_insert haV] using
      congrArg (fun W : Finset ℕ => W.erase a) hUV

/-- The first elementary moment is the reciprocal sum itself. -/
theorem reciprocalMoment_one (A : Finset ℕ) :
    reciprocalMoment A 1 = ∑ a ∈ A, 1 / (a : ℝ) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [reciprocalMoment_insert ha 0, reciprocalMoment_zero, ih,
      Finset.sum_insert ha]
    ring

/-- Exact pair identity, retaining the diagonal square contribution. -/
theorem moment_two_identity (A : Finset ℕ) :
    2 * reciprocalMoment A 2 + (∑ a ∈ A, (1 / (a : ℝ)) ^ 2) =
      (∑ a ∈ A, 1 / (a : ℝ)) ^ 2 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [reciprocalMoment_insert ha 1, reciprocalMoment_one,
      Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith only [ih]

/-- Dropping the nonnegative diagonal gives the standard pair upper bound. -/
theorem moment_two_le_square (A : Finset ℕ) :
    2 * reciprocalMoment A 2 ≤ (∑ a ∈ A, 1 / (a : ℝ)) ^ 2 := by
  have hsq : 0 ≤ ∑ a ∈ A, (1 / (a : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [moment_two_identity A]

/-- A cap on every reciprocal weight forces a lower bound for the pair moment. -/
theorem moment_concentration (A : Finset ℕ) (w : ℝ)
    (hbound : ∀ a ∈ A, 1 / (a : ℝ) ≤ w) :
    (∑ a ∈ A, 1 / (a : ℝ)) * ((∑ a ∈ A, 1 / (a : ℝ)) - w) ≤
      2 * reciprocalMoment A 2 := by
  have hsq : (∑ a ∈ A, (1 / (a : ℝ)) ^ 2) ≤
      w * (∑ a ∈ A, 1 / (a : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    have hx : 0 ≤ 1 / (a : ℝ) :=
      div_nonneg zero_le_one (Nat.cast_nonneg a)
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (hbound a ha) hx
  nlinarith [moment_two_identity A]

/-- The triple moment is controlled by the first and second moments. -/
theorem moment_three_le (A : Finset ℕ) :
    3 * reciprocalMoment A 3 ≤
      (∑ a ∈ A, 1 / (a : ℝ)) * reciprocalMoment A 2 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [reciprocalMoment_insert ha 2, reciprocalMoment_insert ha 1,
      reciprocalMoment_one, Finset.sum_insert ha]
    have hx : 0 ≤ 1 / (a : ℝ) :=
      div_nonneg zero_le_one (Nat.cast_nonneg a)
    have hs : 0 ≤ ∑ b ∈ A, 1 / (b : ℝ) :=
      Finset.sum_nonneg fun b _ => div_nonneg zero_le_one (Nat.cast_nonneg b)
    have hpair := mul_le_mul_of_nonneg_left (moment_two_le_square A) hx
    have hsquare : 0 ≤ (1 / (a : ℝ)) ^ 2 * (∑ b ∈ A, 1 / (b : ℝ)) :=
      mul_nonneg (sq_nonneg _) hs
    nlinarith only [ih, hpair, hsquare]

end Erdos783

#print axioms Erdos783.reciprocalMoment_zero
#print axioms Erdos783.reciprocalMoment_empty_succ
#print axioms Erdos783.reciprocalMoment_insert
#print axioms Erdos783.reciprocalMoment_one
#print axioms Erdos783.moment_two_identity
#print axioms Erdos783.moment_two_le_square
#print axioms Erdos783.moment_concentration
#print axioms Erdos783.moment_three_le

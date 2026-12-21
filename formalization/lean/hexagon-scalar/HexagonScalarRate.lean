import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HexagonScalar

/-- A uniform majorant at the faster exponent for the scalar envelope,
after dividing out its velocity prefactor. -/
theorem sharp_rate_majorant {v s t : ℝ} (hv : 1 ≤ v) (ht : 0 ≤ t) :
    Real.exp s * min t (v * t^2 * Real.exp (v*(t-s))) ≤
      if t ≤ s-1 then t^2 * Real.exp t else t * Real.exp (t+1) := by
  split
  next h =>
    have ha : v-1 ≤ (v-1)*(s-t) := by
      nlinarith [mul_nonneg (show 0 ≤ v-1 by linarith) (show 0 ≤ s-t-1 by linarith)]
    have hb : v ≤ Real.exp ((v-1)*(s-t)) := calc
      v ≤ Real.exp (v-1) := by linarith [Real.add_one_le_exp (v-1)]
      _ ≤ _ := Real.exp_le_exp.mpr ha
    calc
      _ ≤ Real.exp s * (v * t^2 * Real.exp (v*(t-s))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le
      _ = (t^2 * Real.exp (v*(t-s)+s)) * v := by rw [Real.exp_add]; ring
      _ ≤ (t^2 * Real.exp (v*(t-s)+s)) * Real.exp ((v-1)*(s-t)) :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      _ = t^2 * Real.exp t := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  next h =>
    calc
      _ ≤ Real.exp s * t := mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_comm (Real.exp s)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push Not at h; linarith)) ht

/-- At unit velocity the normalized envelope is attained on a fixed
positive-measure interval for every sufficiently large separation. -/
theorem rate_saturates_on_interval {s t : ℝ} (hs : 3 ≤ s) (ht : 1 ≤ t) (ht' : t ≤ 2) :
    Real.exp s * min t (t^2 * Real.exp (t-s)) = t^2 * Real.exp t := by
  have ht0 : 0 ≤ t := by linarith
  have h₁ : t ≤ Real.exp (s-t) := calc
    t ≤ 2 := ht'
    _ ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    _ ≤ Real.exp (s-t) := Real.exp_le_exp.mpr (by linarith)
  have h₂ : t^2 * Real.exp (t-s) ≤ t := by
    rw [show t-s = -(s-t) by ring, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    calc
      t^2 = t * t := by ring
      _ ≤ t * Real.exp (s-t) := mul_le_mul_of_nonneg_left h₁ ht0
  rw [min_eq_right h₂]
  calc
    Real.exp s * (t^2 * Real.exp (t-s)) = t^2 * (Real.exp s * Real.exp (t-s)) := by ring
    _ = t^2 * Real.exp t := by rw [← Real.exp_add, show s + (t-s) = t by ring]

end HexagonScalar

#print axioms HexagonScalar.sharp_rate_majorant
#print axioms HexagonScalar.rate_saturates_on_interval

/-
Copyright (c) 2026 Svyable. Released under the MIT license.
Finite scalar inequalities. Arithmetic incidence hypotheses are explicit;
the module alone is not a theorem about coprime sets.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Erdos783

theorem repair_sq_le_eighteen
    (D w r t : ℝ) (hw : 0 ≤ w) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hsmall : (w + r) * r ≤ 12 * D) (hstar : w * t ≤ 2 * D) :
    (min (w + r) (r + t)) ^ 2 ≤ 18 * D := by
  let z := min (w + r) (r + t)
  have hz : 0 ≤ z := le_min (by linarith) (by linarith)
  have hzs : z ≤ w + r := min_le_left _ _
  have hzt : z ≤ r + t := min_le_right _ _
  change z ^ 2 ≤ 18 * D
  by_cases h : 2 * z ≤ 3 * r
  · have h1 := mul_nonneg (sub_nonneg.mpr hzs) hr
    have h2 := mul_nonneg (sub_nonneg.mpr h) hz
    nlinarith
  · have hzw : z ≤ 3 * w := by linarith
    have hzt' : z ≤ 3 * t := by linarith
    have hp := mul_le_mul hzw hzt' hz (by positivity : (0 : ℝ) ≤ 3 * w)
    nlinarith

/-- Stronger scalar interface: the arithmetic additive budget
must be proved separately before using this constant for a coprime family. -/
theorem repair_sq_le_joint_budget
    (D w r t : ℝ) (hw : 0 ≤ w) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hbudget : (w + r) * r + 6 * w * t ≤ 12 * D) :
    23 * (min (w + r) (r + t)) ^ 2 ≤ 288 * D := by
  let z := min (w + r) (r + t)
  have hzr : r ≤ z := le_min (by linarith) (by linarith)
  have hzs : z ≤ w + r := min_le_left _ _
  have hzt : z ≤ r + t := min_le_right _ _
  have hzw : z - r ≤ w := by linarith
  have hzt' : z - r ≤ t := by linarith
  have hp := mul_le_mul hzw hzt' (sub_nonneg.mpr hzr) hw
  have hs := mul_nonneg (sub_nonneg.mpr hzs) hr
  have hsq := sq_nonneg (12 * r - 11 * z)
  change 23 * z ^ 2 ≤ 288 * D
  nlinarith

/-- Sharp for the two scalar budgets, not claimed an arithmetic extremizer. -/
theorem separate_budget_sharpness :
    ((1 / 3 + 2 / 3 : ℝ) * (2 / 3) = 12 * (1 / 18)) ∧
    ((1 / 3 : ℝ) * (1 / 3) = 2 * (1 / 18)) ∧
    (min (1 / 3 + 2 / 3 : ℝ) (2 / 3 + 1 / 3)) ^ 2 = 18 * (1 / 18) := by
  norm_num

/-- Sharpness of the numerical additive-budget interface only. -/
theorem joint_budget_sharpness :
    ((1 / 12 + 11 / 12 : ℝ) * (11 / 12) + 6 * (1 / 12) * (1 / 12)
      = 12 * (23 / 288)) ∧
    23 * (min (1 / 12 + 11 / 12 : ℝ) (11 / 12 + 1 / 12)) ^ 2 =
      288 * (23 / 288) := by
  norm_num

#print axioms repair_sq_le_eighteen
#print axioms repair_sq_le_joint_budget
#print axioms separate_budget_sharpness
#print axioms joint_budget_sharpness
end Erdos783

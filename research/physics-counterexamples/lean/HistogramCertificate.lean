module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

public section

open scoped BigOperators

namespace QN19

/-- Nonpositive weights turn feasible upper inequalities into a lower
certificate for the minimization objective. The equality term has no sign
restriction; the application uses it only for the calibrated histogram. -/
theorem lower_certificate {I J : Type*} [Fintype I] [Fintype J]
    (row bound dual : I → ℝ) (eqrow eqbound mult : J → ℝ) (value : ℝ)
    (feasible : ∀ i, row i ≤ bound i)
    (equalities : ∀ j, eqrow j = eqbound j)
    (dual_nonpos : ∀ i, dual i ≤ 0)
    (stationarity : value = (∑ i, dual i * row i) + ∑ j, mult j * eqrow j) :
    (∑ i, dual i * bound i) + (∑ j, mult j * eqbound j) ≤ value := by
  rw [stationarity]
  apply add_le_add
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonpos_left (feasible i) (dual_nonpos i)
  · simp only [equalities, le_refl]

theorem exact_histogram_delta :
    (28981 : ℝ) / 59049 - 28953 / 59049 = 28 / 59049 ∧ 0 < (28 : ℝ) / 59049 := by
  norm_num

#print axioms lower_certificate
#print axioms exact_histogram_delta

end QN19

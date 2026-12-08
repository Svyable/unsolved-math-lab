import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CliqueRatioDual

theorem consecutive_product_nonneg (a : ℤ) : 0 ≤ a * (a - 1) := by
  by_cases ha : a ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos ha (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- Twice the per-clique score for the core joined to disjoint leaf cliques. -/
def score (u v : ℤ) : ℤ :=
  2 * u * v - 2 * u * (u - 1) - v * (v - 1)

theorem score_le_two (u v : ℤ) : score u v ≤ 2 := by
  have h₁ := consecutive_product_nonneg (u - 1)
  have h₂ := consecutive_product_nonneg (v - u)
  unfold score
  nlinarith only [h₁,h₂]

/-- Abstract edge-accounting certificate for a partition into scored cliques. -/
theorem certificate {ι : Type*} (parts : Finset ι) (leafSize coreSize : ι → ℤ)
    (S : ℤ) (hS : S ≤ parts.sum (fun i => score (leafSize i) (coreSize i))) :
    S ≤ 2 * (parts.card : ℤ) := by
  refine hS.trans ?_
  calc
    parts.sum (fun i => score (leafSize i) (coreSize i)) ≤
        parts.sum (fun _ => (2 : ℤ)) :=
      Finset.sum_le_sum fun i _ => score_le_two (leafSize i) (coreSize i)
    _ = 2 * (parts.card : ℤ) := by simp [mul_comm]

end CliqueRatioDual

#print axioms CliqueRatioDual.score_le_two
#print axioms CliqueRatioDual.certificate

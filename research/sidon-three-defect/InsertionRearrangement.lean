module
public import Lean
@[expose] public section

namespace InsertionRearrangement

/-- Twice the total continuous length of the two negative tails is bounded
by the endpoint case, uniformly in the insertion coordinate. -/
theorem tail_length_bound (v x t : Nat) (hx : x ≤ v) (ht : t ≤ v) :
    (x - t) + (v - x - t) ≤ v - t := by
  omega

/-- Algebra after the zero-discrepancy squared budget is factored.
c=8 is the arbitrary-position model; c=4 is the centered model. -/
theorem factorized_budget (m k c : Nat) (hk : k < m)
    (h : (m-k)*(m-k) ≤ (c*k)*(m-k)) :
    m ≤ (c+1)*k := by
  have hh : m-k ≤ c*k := Nat.le_of_mul_le_mul_right h (by omega)
  rw [Nat.add_mul, Nat.one_mul]
  omega

end InsertionRearrangement
#print axioms InsertionRearrangement.tail_length_bound
#print axioms InsertionRearrangement.factorized_budget

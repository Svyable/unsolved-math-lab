module
import Lean

namespace MixedGenusTwo

/-- Integral adjunction saturation splits evenly across two square-zero genus-two summands. -/
theorem adjunctionSplit (a b K : Int)
    (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2)
    (hK : K = -4 ∨ K = 4) (hsum : a + b = K) :
    a = b ∧ 2 * a = K := by omega

/-- An orbit with at least four chambers cannot have genus at most two
if its polygon makes seven or more distinct-colour transitions. -/
theorem transitionBound (size m : Int) (hs : 4 ≤ size)
    (hχ : -8 ≤ size * (4 - m)) : m ≤ 6 := by
  apply Int.le_of_not_gt
  intro h
  have hm : 3 ≤ m - 4 := by omega
  have hm' : 0 ≤ m - 4 := by omega
  have h1 : 4 * (m - 4) ≤ size * (m - 4) :=
    Int.mul_le_mul_of_nonneg_right hs hm'
  have h2 : size * (4 - m) = -(size * (m - 4)) := by
    rw [← Int.mul_neg]
    congr 1
    omega
  omega

end MixedGenusTwo

#print axioms MixedGenusTwo.adjunctionSplit
#print axioms MixedGenusTwo.transitionBound

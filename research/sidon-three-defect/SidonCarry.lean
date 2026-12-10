import Lean
namespace SidonCarry
/-- In a grid of width p, different positive column gaps can collide only
in neighboring columns, and the offset difference pays exactly one cell. -/
theorem neighboring_columns (p : Int) (hp : 0 < p) (c d a b : Int)
    (hcd : c < d) (ha : -p < a ∧ a < p) (hb : -p < b ∧ b < p)
    (heq : p*c+a = p*d+b) :
    d = c+1 ∧ a = b+p ∧ 0 < a ∧ b < 0 := by
  have hm : p*(c+2) = p*c+2*p := by
    rw [Int.mul_add]
    omega
  have hgap : d < c+2 := by
    by_cases hh : d < c+2
    · exact hh
    · have hn : c+2 ≤ d := by omega
      have h := Int.mul_le_mul_of_nonneg_left hn (by omega : 0 ≤ p)
      omega
  have hsucc : d = c+1 := by omega
  subst d
  rw [Int.mul_add, Int.mul_one] at heq
  omega

theorem neighboring_carry (p c delta : Int) :
    p*c+delta = p*(c+1)+(delta-p) := by
  rw [Int.mul_add, Int.mul_one]
  omega

#print axioms neighboring_columns
#print axioms neighboring_carry
end SidonCarry

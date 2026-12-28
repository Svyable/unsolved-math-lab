import EccentricPolyaNineLow
import EccentricPolyaNineHigh
import EccentricPolyaNineCommon

namespace EccentricPolya.Nine
variable {r d : ℝ}
noncomputable def oddForm (r d a b c e f : ℝ) :=
  if 5*r ≤ 2 then lowS0 r d a b c e f else highS0 r d a b c e f

theorem switchNine (h : Hole r d) (a b c e f u v w z t : ℝ)
    (hn : (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∨
      (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0)) :
    0 < oddForm r d a b c e f + commonS0 r d u v w z t := by
  by_cases he : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0
  · have hp : 0 < oddForm r d a b c e f := by
      unfold oddForm
      split
      · rename_i hl
        exact lowS0Pos h a b c e f (Or.inl hl) he
      · rename_i hl
        exact highS0Pos h a b c e f (Or.inl (le_of_not_ge hl)) he
    by_cases ho : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0
    · exact add_pos hp (commonS0Pos h u v w z t ho)
    · simp at ho
      simpa [commonS0,ho.1,ho.2.1,ho.2.2.1,ho.2.2.2.1,ho.2.2.2.2] using hp
  · have hp := commonS0Pos h u v w z t (hn.resolve_left he)
    simp at he
    simpa [oddForm,lowS0,highS0,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2] using hp

end EccentricPolya.Nine
#print axioms EccentricPolya.Nine.switchNine

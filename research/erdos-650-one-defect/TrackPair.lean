import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination

namespace Erdos650.OneDefect

/-- Two positions of a consecutive affine track determine its stride. -/
theorem track_pair_injective {D : Type*} (p d : D → ℤ)
    (hd : Function.Injective d) {i j : ℤ} (hij : i ≠ j) :
    Function.Injective (fun a => (p a + i * d a, p a + j * d a)) := by
  intro a b h
  have h₁ : p a + i * d a = p b + i * d b := congrArg Prod.fst h
  have h₂ : p a + j * d a = p b + j * d b := congrArg Prod.snd h
  have hp : (j - i) * (d a - d b) = 0 := by
    linear_combination h₂ - h₁
  apply hd
  rcases mul_eq_zero.mp hp with he | he
  · exact False.elim (hij (sub_eq_zero.mp he).symm)
  · exact sub_eq_zero.mp he

/-- Two distinct strides can divide the same pair of arbitrary marks. -/
theorem arbitrary_marks_not_unique :
    (2 : ℤ) ≠ 3 ∧ (2 : ℤ) ∣ 6 ∧ (2 : ℤ) ∣ 18 ∧
    (3 : ℤ) ∣ 6 ∧ (3 : ℤ) ∣ 18 := by decide

#print axioms track_pair_injective
#print axioms arbitrary_marks_not_unique

end Erdos650.OneDefect

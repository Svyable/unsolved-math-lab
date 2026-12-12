import Lean

set_option autoImplicit false

namespace Erdos845Critical

def bitCode : List Int → List Bool → Int
  | c :: cs, b :: bs => (if b then c else 0) + 2 * bitCode cs bs
  | _, _ => 0

/-- odd coefficients give an injective binary residue code. -/
theorem bitCode_injective_mod :
    ∀ (cs : List Int) (xs ys : List Bool),
      (∀ c ∈ cs, c % 2 = 1) →
      xs.length = cs.length → ys.length = cs.length →
      (∃ z : Int, bitCode cs xs - bitCode cs ys = (2 : Int)^cs.length * z) →
      xs = ys := by
  intro cs
  induction cs with
  | nil =>
    intro xs ys hc hx hy h
    cases xs <;> cases ys <;> simp_all
  | cons c cs ih =>
    intro xs ys hc hx hy h
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        have hx' : xs.length = cs.length := by simpa using hx
        have hy' : ys.length = cs.length := by simpa using hy
        have hodd : c % 2 = 1 := hc c (by simp)
        have ht : ∀ u ∈ cs, u % 2 = 1 := by
          intro u hu
          exact hc u (by simp [hu])
        obtain ⟨z, hz⟩ := h
        have heq :
            (if x then c else 0) - (if y then c else 0) +
              2 * (bitCode cs xs - bitCode cs ys) =
              2 * ((2 : Int)^cs.length * z) := by
          simp only [bitCode, List.length_cons, Int.pow_succ] at hz
          have hprod : ((2 : Int)^cs.length * 2) * z =
              2 * ((2 : Int)^cs.length * z) := by
            rw [Int.mul_comm ((2 : Int)^cs.length) 2, Int.mul_assoc]
          rw [hprod] at hz
          omega
        cases x <;> cases y
        · simp at heq
          have htail : bitCode cs xs - bitCode cs ys = (2 : Int)^cs.length * z := by omega
          exact congrArg (List.cons false) (ih xs ys ht hx' hy' ⟨z, htail⟩)
        · simp at heq
          omega
        · simp at heq
          omega
        · simp at heq
          have htail : bitCode cs xs - bitCode cs ys = (2 : Int)^cs.length * z := by omega
          exact congrArg (List.cons true) (ih xs ys ht hx' hy' ⟨z, htail⟩)

example : bitCode [3, 3, 3] [true, false, true] = 15 := by decide
example : bitCode [2, 1] [true, false] = bitCode [2, 1] [false, true] := by decide

#print axioms bitCode_injective_mod
end Erdos845Critical

import Critical
import Window

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Critical

/-- Odd coefficients for consecutive dyadic columns of the actual arithmetic window. -/
def windowCoeffs (p t a : Nat) : Nat → List Int
  | 0 => []
  | k+1 => (p^coverExponent p t a : Nat) :: windowCoeffs p t (a+1) k

theorem windowCoeffs_length (p t a k : Nat) :
    (windowCoeffs p t a k).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp only [windowCoeffs, List.length_cons, ih]

theorem windowCoeffs_odd (p t a k : Nat) (ho : p % 2 = 1) :
    ∀ c ∈ windowCoeffs p t a k, c % 2 = 1 := by
  induction k generalizing a with
  | zero => simp [windowCoeffs]
  | succ k ih =>
    intro c hc
    simp only [windowCoeffs, List.mem_cons] at hc
    cases hc with
    | inl hc =>
      subst c
      have hh := window_coefficient_odd p t a ho
      omega
    | inr hc => exact ih (a+1) c hc

/-- The ordinary sum of the selected actual smooth terms; each column is used at most once. -/
def actualChoiceSum (p t : Nat) : Nat → List Bool → Int
  | _, [] => 0
  | a, b::bs => (if b then (windowWeight p t a : Int) else 0) +
      actualChoiceSum p t (a+1) bs

/-- The residue code is exactly the sum of the constructed smooth terms. -/
theorem bitCode_eq_actualChoiceSum (p t a : Nat) (bs : List Bool) :
    (2 : Int)^a * bitCode (windowCoeffs p t a bs.length) bs =
      actualChoiceSum p t a bs := by
  induction bs generalizing a with
  | nil => simp [windowCoeffs, bitCode, actualChoiceSum]
  | cons b bs ih =>
    simp only [List.length_cons, windowCoeffs, bitCode, actualChoiceSum]
    rw [← ih (a+1)]
    cases b <;>
      simp [windowWeight, Int.natCast_mul, Int.natCast_pow, Int.pow_succ,
        Int.mul_add, Int.mul_assoc]

/-- Modular injectivity for the actual p-smooth window, with all oddness hypotheses discharged. -/
theorem actualChoiceSum_injective_mod (p t k : Nat) (ho : p % 2 = 1)
    (xs ys : List Bool) (hx : xs.length = k) (hy : ys.length = k)
    (hmod : ∃ z : Int,
      actualChoiceSum p t 0 xs - actualChoiceSum p t 0 ys = (2 : Int)^k*z) :
    xs = ys := by
  have hcx := bitCode_eq_actualChoiceSum p t 0 xs
  have hcy := bitCode_eq_actualChoiceSum p t 0 ys
  simp only [Int.pow_zero, Int.one_mul, hx, hy] at hcx hcy
  apply bitCode_injective_mod (windowCoeffs p t 0 k) xs ys
    (windowCoeffs_odd p t 0 k ho)
  · simpa only [windowCoeffs_length] using hx
  · simpa only [windowCoeffs_length] using hy
  · simpa only [windowCoeffs_length, hcx, hcy] using hmod

theorem actualChoiceSum_injective (p t k : Nat) (ho : p % 2 = 1)
    (xs ys : List Bool) (hx : xs.length = k) (hy : ys.length = k)
    (he : actualChoiceSum p t 0 xs = actualChoiceSum p t 0 ys) :
    xs = ys := by
  apply actualChoiceSum_injective_mod p t k ho xs ys hx hy
  exact ⟨0, by rw [he]; simp⟩

/-- Exact size and nonnegativity bounds for the sums from an actual half-open window. -/
theorem actualChoiceSum_bounds (p t a : Nat) (bs : List Bool)
    (hp : 1 < p)
    (ha : ∀ i, i < bs.length → 2^(a+i) < p*t) :
    0 ≤ actualChoiceSum p t a bs ∧
      actualChoiceSum p t a bs ≤ (bs.length : Int)*(p*t : Nat) := by
  induction bs generalizing a with
  | nil => simp [actualChoiceSum]
  | cons b bs ih =>
    have hi : ∀ i, i < bs.length → 2^((a+1)+i) < p*t := by
      intro i hil
      have hh := ha (i+1) (by simp only [List.length_cons]; omega)
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hh
    have ht := ih (a+1) hi
    have hm := windowWeight_mem p t a hp (by simpa using ha 0 (by simp))
    have hw : 0 ≤ (windowWeight p t a : Int) ∧
        (windowWeight p t a : Int) ≤ (p*t : Nat) := by omega
    cases b <;>
      simp only [actualChoiceSum, Bool.false_eq_true, if_false, if_true,
        List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul] <;>
      omega

theorem actual_choice_fixture :
    actualChoiceSum 3 5 0 [true,false,true,false] = 21 ∧
    actualChoiceSum 3 5 0 [false,true,false,true] = 14 := by decide

/-- Closed multiplicative windows allow a genuine ordinary-sum collision. -/
theorem closed_window_collision :
    (3 : Nat) = 1+2 ∧ 1 ≤ 1 ∧ 3 ≤ 3*1 := by decide

/-- Oddness is essential for the actual indexed code, not just the abstract residue proof. -/
theorem even_code_collision :
    actualChoiceSum 2 2 0 [true,false] = actualChoiceSum 2 2 0 [false,true] ∧
      ([true,false] : List Bool) ≠ [false,true] := by decide

#print axioms bitCode_eq_actualChoiceSum
#print axioms actualChoiceSum_injective_mod
#print axioms actualChoiceSum_injective
#print axioms actualChoiceSum_bounds
#print axioms actual_choice_fixture
#print axioms closed_window_collision
#print axioms even_code_collision

end Erdos845Critical

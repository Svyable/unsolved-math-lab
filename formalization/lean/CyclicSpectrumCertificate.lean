import Lean

/-!
# Finite meridional certificate for the degree-six example

This file checks the explicit permutation assignments only. It does not
formalize ribbon realization, Alexander triviality, group rank, or the
complete spectrum theorem. Permutations act on the right factor first.
-/

namespace CyclicSpectrum

abbrev Perm := List Nat

def unit : Perm := [0, 1, 2, 3, 4]

def entry (p : Perm) (i : Nat) : Nat := (p[i]?).getD 0

def mul (p q : Perm) : Perm :=
  (List.range 5).map (fun i => entry p (entry q i))

def inv (p : Perm) : Perm :=
  (List.range 5).map (fun i => ((List.range 5).find? (fun j => entry p j == i)).getD 0)

def pow (p : Perm) : Nat → Perm
  | 0 => unit
  | n + 1 => mul (pow p n) p

def comm (p q : Perm) : Perm :=
  mul (mul (mul p q) (inv p)) (inv q)

def conj (p q : Perm) : Perm := mul (mul p q) (inv p)

def x : Perm := [1, 2, 0, 4, 3]
def y : Perm := [1, 3, 4, 0, 2]

def w : Perm := comm (conj x (comm (pow x 2) (pow y 2))) (comm (pow x 3) (pow y 3))

theorem x_order_six :
    pow x 6 = unit ∧ pow x 1 ≠ unit ∧ pow x 2 ≠ unit ∧ pow x 3 ≠ unit := by
  decide

theorem y_order_six :
    pow y 6 = unit ∧ pow y 1 ≠ unit ∧ pow y 2 ≠ unit ∧ pow y 3 ≠ unit := by
  decide

theorem word_value : w = [3, 0, 1, 4, 2] := by decide

theorem ribbon_relation : mul y w = mul w x := by decide

theorem nontrivial_kernel_element : mul y (inv x) ≠ unit := by decide

theorem x_valid : mul x (inv x) = unit ∧ mul (inv x) x = unit := by decide
theorem y_valid : mul y (inv y) = unit ∧ mul (inv y) y = unit := by decide

#print axioms x_order_six
#print axioms y_order_six
#print axioms word_value
#print axioms ribbon_relation
#print axioms nontrivial_kernel_element
#print axioms x_valid
#print axioms y_valid

end CyclicSpectrum

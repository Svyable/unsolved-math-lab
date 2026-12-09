import Lean

/-! Conditional finite-model checks. No geometric facts are axiomatized.
The list of allowed colors is an input from the Python reconstruction.
This module does not establish the geometric bridge or symplecticity. -/
namespace Topology4D

def allowed : List Nat := [0, 15, 48, 63, 127]

/-- Subsets encoded by the five bits of a mask. -/
def selected (mask : Nat) : List Nat :=
  ((List.range 5).filter (fun i => mask.testBit i)).map
    (fun i => allowed[i]!)

def valid (mask : Nat) : Bool :=
  let s := selected mask
  s.contains 0 && s.all (fun a => s.all (fun b => s.contains (Nat.xor a b)))

/-- Exhaustive classification over the 32 possible subsets.
The masks encode the identity, four order-two groups, and one order-four group. -/
theorem finite_classification :
    (List.range 32).filter valid = [1, 3, 5, 9, 15, 17] := by decide

theorem finite_order_bound :
    ((List.range 32).filter valid).all (fun m => (selected m).length <= 4) = true := by decide

theorem unique_order_four :
    ((List.range 32).filter valid).filter (fun m => (selected m).length == 4) = [15] := by decide

theorem order_four_elements : selected 15 = [0, 15, 48, 63] := by decide

theorem forbidden_rank20 : ¬ (10 * (16 : Nat) + 16 <= 8 * 20) := by decide
theorem geography_gap : 8 * (86 : Nat) < 11 * 64 := by decide
theorem quotient_euler : (4 : Nat) * 272 = 1088 := by decide
theorem quotient_betti (b2 : Nat) (h : b2 + 2 = 272 + 2 * 5) :
    b2 = 280 := by omega
theorem quotient_canonical_square : 2 * (272 : Nat) = 544 := by decide

#print axioms finite_classification
#print axioms finite_order_bound
#print axioms unique_order_four
#print axioms order_four_elements
#print axioms forbidden_rank20
#print axioms geography_gap
#print axioms quotient_euler
#print axioms quotient_betti
#print axioms quotient_canonical_square

end Topology4D

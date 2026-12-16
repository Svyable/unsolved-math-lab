module

public import Mathlib.Tactic.Ring

/-! Scalar bookkeeping for the Sidon energy-defect identity. -/

@[expose] public section

namespace SidonDefect

/-- The exact scalar relation behind the three nonnegative defect terms. -/
theorem three_defects {R : Type*} [CommRing R] (M U k D V P E : R)
    (hE : E = U - 2 * D) (hV : M * V = M * E - P ^ 2) :
    M * U - k ^ 2 = 2 * M * D + M * V + (P - k) * (P + k) := by
  rw [hV, hE]
  ring

end SidonDefect

#print axioms SidonDefect.three_defects

import Lean

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Critical.Budget

/-- Combine the actual packing count and the number of distinct values in each band.
No cancellation, positive denominator, or division is needed. -/
theorem final_budget (D A q m M N : Nat)
    (hD : D ≤ 16 * A * q * m) (hAM : A ≤ M) (hMN : m * M ≤ 2 * N) :
    D ≤ 32 * q * N := by
  have hmA : m * A ≤ 2 * N :=
    Nat.le_trans (Nat.mul_le_mul_left m hAM) hMN
  calc
    D ≤ 16 * A * q * m := hD
    _ = (16 * q) * (m * A) := by ac_rfl
    _ ≤ (16 * q) * (2 * N) := Nat.mul_le_mul_left (16 * q) hmA
    _ = ((16 * 2) * q) * N := by ac_rfl
    _ = 32 * q * N := rfl

/-- The actual packing cost is at most the uniform cost used in the final bound. -/
theorem packing_unit_le (A q : Nat) (hq : 0 < q) :
    12 * A * q + 4 * A ≤ 16 * A * q := by
  have ha : A ≤ A * q := by
    have h := Nat.mul_le_mul_left A (Nat.succ_le_of_lt hq)
    simpa only [Nat.mul_one] using h
  have h4 := Nat.mul_le_mul_left 4 ha
  simp only [Nat.mul_assoc]
  omega

/-- Bands of doubled radius `4*A*q` are disjoint at center gap `12*A*q`. -/
theorem strict_band_separation (A q : Nat) (hA : 0 < A) (hq : 0 < q) :
    2 * (4 * A * q) < 12 * A * q := by
  have h := Nat.mul_pos hA hq
  simp only [Nat.mul_assoc]
  omega

/-- The interface lower bound `A≤M` cannot be omitted. -/
theorem band_supply_falsifier :
    48 ≤ 16 * 3 * 1 * 1 ∧ 1 * 1 ≤ 2 * 1 ∧ ¬ 48 ≤ 32 * 1 * 1 := by
  decide

theorem zero_q_boundary :
    ∀ (A m M N : Nat), A ≤ M → m * M ≤ 2 * N → 0 ≤ 32 * 0 * N := by
  intro A m M N hAM hMN
  exact final_budget 0 A 0 m M N (by simp) hAM hMN

#print axioms final_budget
#print axioms packing_unit_le
#print axioms strict_band_separation
#print axioms band_supply_falsifier
#print axioms zero_q_boundary

end Erdos845Critical.Budget

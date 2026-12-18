/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Lean

set_option autoImplicit false

namespace SidonStraddleWinding

/-- A positive winding forces both endpoints below the insertion mark. -/
theorem positive_winding_below (v x w y u : Int)
    (hw : w < v) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (eq : x+w = y+u+v) : y < x ∧ u < x := by omega

/-- A negative winding forces both endpoints above the insertion mark. -/
theorem negative_winding_above (v x w y u : Int)
    (hw : 0 ≤ w) (hy : y < v) (hu : u < v)
    (eq : x+w+v = y+u) : x < y ∧ x < u := by omega

/-- Source endpoints on opposite sides of the new mark give a collision
in the linear cut, not merely modulo the cycle. -/
theorem straddling_collision (v x w y u : Int) (hv : 0 < v)
    (hx : 0 ≤ x ∧ x < v) (hw : 0 ≤ w ∧ w < v)
    (hy : 0 ≤ y ∧ y < v) (hu : 0 ≤ u ∧ u < v)
    (congruence : v ∣ x+w-y-u)
    (straddle : (y ≤ x ∧ x ≤ u) ∨ (u ≤ x ∧ x ≤ y)) :
    x+w = y+u := by
  obtain ⟨q, eq⟩ := congruence
  rw [Int.mul_comm v q] at eq
  have lo : -1 ≤ q := by
    by_cases good : -1 ≤ q
    · exact good
    · have p := Int.mul_le_mul_of_nonneg_right (show q ≤ -2 by omega) (show 0 ≤ v by omega)
      omega
  have hi : q ≤ 1 := by
    by_cases good : q ≤ 1
    · exact good
    · have p := Int.mul_le_mul_of_nonneg_right (show 2 ≤ q by omega) (show 0 ≤ v by omega)
      omega
  have cases : q = -1 ∨ q = 0 ∨ q = 1 := by omega
  rcases cases with rfl | rfl | rfl
  · have := negative_winding_above v x w y u hw.1 hy.2 hu.2 (by omega)
    omega
  · omega
  · have := positive_winding_below v x w y u hw.2 hy.1 hu.1 (by omega)
    omega

-- Cyclic mark set {0,2,6} modulo 7 is perfect, yet 5 inserts freely
-- in the linear cut. All six positive pair differences remain distinct.
example : ([2,6,5,4,1,3] : List Nat).Nodup := by decide
example : ([2, 5, 6, 3, 4, 1] : List Nat).Nodup := by decide

end SidonStraddleWinding

#print axioms SidonStraddleWinding.positive_winding_below
#print axioms SidonStraddleWinding.negative_winding_above
#print axioms SidonStraddleWinding.straddling_collision

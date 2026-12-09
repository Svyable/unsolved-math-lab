import Mathlib

/-! Elementary arithmetic fragments of the polygon-sphere argument.
Not yet kernel-checked. No geometric or SW assumptions formalized here. -/
namespace Topology4D

theorem polygon_transition_bound (p m r : ℤ)
    (hp : 0 < p) (hr : r ≤ m) (he : 2 = p * (4 - m)) :
    r ≤ 3 := by
  by_contra h
  have hm : 4 ≤ m := by omega
  have hz : p * (4 - m) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp) (by omega)
  omega

theorem square_zero_from_reversal (s : ℤ) (h : s = -s) : s = 0 := by
  omega

end Topology4D

import Mathlib.Tactic

/-! Finite arithmetic core for the open 3N projection transfer. -/
namespace Erdos650Projection

/-- The three marked offsets are exactly the hits in the open window. -/
theorem open_window_exact_hits (h u v x z : ℤ)
    (hh : 0 < h) (hu : 0 ≤ u) (hu' : u ≤ h) (hv : 0 ≤ v) (hv' : v ≤ h)
    (hdiv : 12*h+1+v-u ∣ x+(6*h+2*u)) :
    (0 < z ∧ z < 3*(13*h+1) ∧ (12*h+1+v-u ∣ x+z)) ↔
      z = 6*h+2*u ∨ z = 18*h+1+u+v ∨ z = 30*h+2+2*v := by
  let d := 12*h+1+v-u
  let w := 6*h+2*u
  have hd : 0 < d := by dsimp [d]; omega
  have hw : w - d < 0 := by dsimp [w, d]; omega
  have h3 : 3*(13*h+1) ≤ w + 3*d := by dsimp [w, d]; omega
  change (0 < z ∧ z < 3*(13*h+1) ∧ d ∣ x+z) ↔ _
  change d ∣ x+w at hdiv
  constructor
  · rintro ⟨hz, hz', hzD⟩
    have hzW : d ∣ z-w := by
      rw [show z-w = (x+z)-(x+w) by ring]
      exact dvd_sub hzD hdiv
    obtain ⟨k, hk⟩ := hzW
    have hk0 : 0 ≤ k := by
      by_contra! h
      have hl := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hd.le
      simp only [mul_neg, mul_one] at hl
      omega
    have hk2 : k ≤ 2 := by
      by_contra! h
      have hl := mul_le_mul_of_nonneg_left (show 3 ≤ k by omega) hd.le
      rw [mul_comm d 3] at hl
      omega
    interval_cases k <;> dsimp [w, d] at hk <;> ring_nf at hk <;> omega
  · intro hz
    rcases hz with h0 | h1 | h2
    · refine ⟨by omega, by omega, ?_⟩
      rw [h0]
      exact hdiv
    · refine ⟨by omega, by omega, ?_⟩
      rw [h1, show x+(18*h+1+u+v) = (x+w)+d by dsimp [w,d]; ring]
      exact dvd_add hdiv (dvd_refl d)
    · refine ⟨by omega, by omega, ?_⟩
      rw [h2, show x+(30*h+2+2*v) = (x+w)+d*2 by dsimp [w,d]; ring]
      exact dvd_add hdiv (dvd_mul_right d (2 : ℤ))

/-- Separated digit concatenation preserves injection of differences. -/
theorem balanced_digit_injective (a b u v : ℤ)
    (hu : -3 ≤ u) (hu' : u ≤ 3) (hv : -3 ≤ v) (hv' : v ≤ 3)
    (h : 7*a+u = 7*b+v) : a = b ∧ u = v := by omega

/-- A common divisor of the spaced strides also divides their unscaled difference
provided it can cancel the spacing factor. -/
theorem stride_dvd_scaled_difference (p K H s t : ℤ)
    (hs : p ∣ K+H*s) (ht : p ∣ K+H*t) : p ∣ H*(t-s) := by
  rw [show H*(t-s) = (K+H*t)-(K+H*s) by ring]
  exact dvd_sub ht hs

#print axioms open_window_exact_hits
#print axioms balanced_digit_injective
#print axioms stride_dvd_scaled_difference

end Erdos650Projection

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite-population variance bound for large entries.
The Sidon application identifies the moments by exact double counting. -/

namespace CenteredRepairBudget

/-- One-sided bound from the high group and complementary group's
Cauchy inequalities. All totals here are centered. -/
theorem tail (s b w d z a c : ℝ)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hd : 0 ≤ d)
    (hw0 : 0 ≤ w) (hz : s * d ≤ z) (ha : z^2 ≤ s * a)
    (hc : z^2 ≤ (b-s) * c) (hw : a+c = w) :
    s * (d^2 * b + w) ≤ b * w := by
  have hz0 : 0 ≤ z := (mul_nonneg hs hd).trans hz
  have hz2 : (s*d)^2 ≤ z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz) (add_nonneg hz0 (mul_nonneg hs hd))]
  have hbs : 0 ≤ b-s := sub_nonneg.mpr hsb
  rcases eq_or_lt_of_le hs with rfl | hsp
  · simpa using mul_nonneg hsb hw0
  · have hv : b * z^2 ≤ s*(b-s)*w := calc
      b * z^2 = (b-s) * z^2 + s * z^2 := by ring
      _ ≤ (b-s) * (s*a) + s * ((b-s)*c) :=
        add_le_add (mul_le_mul_of_nonneg_left ha hbs)
          (mul_le_mul_of_nonneg_left hc hs)
      _ = s * (b-s) * (a+c) := by ring
      _ = _ := by rw [hw]
    have hb : 0 ≤ b := hs.trans hsb
    have h3 := mul_le_mul_of_nonneg_left hz2 hb
    have hh : s * (s * (d^2 * b + w) - b*w) ≤ 0 := by nlinarith
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh hsp)

end CenteredRepairBudget

#print axioms CenteredRepairBudget.tail

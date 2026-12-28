import EccentricPolyaRemainder
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 3200000
variable {d r x y C : ℝ} {k : ℕ}


/-- Sharpen the logarithmic height by retaining the denominator 1+a².
The maximum of (1+a)/(1+a²) is (1+√2)/2. -/
theorem Coordinates.tightHeight (c : Coordinates d r) (p : 0 < 1-r)
    (thin : 1-r ≤ 1/332200000) : c.H ≤ 151/125*(1-r)*(1-c.a) := by
  let a := c.a
  let s := exp (-c.H)
  let h := 1-r
  have ha : 0 ≤ a := c.ha
  have al : a < 1 := c.lt
  have sp : 0 < s := exp_pos _
  have sl : s < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr c.hp)
  have hp : 0 < h := p
  have hs : h ≤ 1/332200000 := thin
  have asmall : a^2 ≤ 1 := pow_le_one₀ ha al.le
  have ds := show a*s < 1 from (mul_le_of_le_one_right ha sl.le).trans_lt al
  have id : (1-s)*(1+a^2*s) = h*(1-a^2*s^2) := by
    have e := c.id
    unfold imageRadius at e
    rw [show radius c.H 0 = s by simp [radius,s],div_eq_iff
      (show 1-(c.a*s)^2 ≠ 0 by change 1-(a*s)^2 ≠ 0; nlinarith [show 0 ≤ a*s by positivity])] at e
    unfold h a
    linarith only [e]
  have sm : 1-s ≤ h := by
    linarith only [id,mul_nonneg (sub_nonneg.mpr sl.le) (show 0 ≤ a^2*s by positivity),
      show 0 ≤ h*a^2*s^2 by positivity]
  have ratio : 1+a ≤ 12072/10000*(1+a^2) := by
    linarith only [sq_nonneg (12072*a-5000),sq_nonneg a]
  have bound : (1-s)*(1+a^2) ≤ h*(1-a)*(1+a)+3*h*(1-s) := by
    have j : a^2*(1+s) ≤ 2 := by
      linarith only [asmall,mul_le_mul_of_nonneg_left sl.le (sq_nonneg a)]
    linarith only [id,mul_le_mul_of_nonneg_right j (show 0 ≤ h*(1-s) by
      exact mul_nonneg hp.le (sub_nonneg.mpr sl.le)),
      mul_le_mul_of_nonneg_right (show a^2*(1-s) ≤ h by
        linarith only [sm,mul_le_mul_of_nonneg_right asmall (sub_nonneg.mpr sl.le)])
        (sub_nonneg.mpr sl.le)]
  have z : 1-s ≤ 12079/10000*h*(1-a) := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+a^2-3*h by linarith [sq_nonneg a])
    linarith only [bound,mul_le_mul_of_nonneg_left
      (show 1+a ≤ 12079/10000*(1+a^2-3*h) by linarith only [ratio,hs,sq_nonneg a])
      (mul_nonneg hp.le (sub_nonneg.mpr al.le))]
  have j := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos sp) sp.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ sp.ne',show log s = -c.H from log_exp _] at j
  apply le_of_mul_le_mul_left _ sp
  change s*c.H ≤ s*(151/125*h*(1-a))
  linarith only [j,z,mul_nonneg (show 0 ≤ 151/125*s-12079/10000 by linarith only [sm,hs])
    (mul_nonneg hp.le (sub_nonneg.mpr al.le))]

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.Coordinates.tightHeight

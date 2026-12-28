import EccentricPolyaDiskLimit
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 3200000
variable {d r x y C : ℝ} {k : ℕ}

/-- A larger unconditional variational range. -/
theorem extendedPrefix (hr : 0 < r) (inside : |d| < 1-r) (kp : 1 ≤ k)
    (thin : 1-r ≤ 1/332200000)
    (limit : 4*(k:ℝ)*380000000^2*(1-r)^5 ≤ 1+r)
    (c : Coordinates d r) : (1-r^2)*c.mu k < 4*k := by
  obtain ⟨y,one,bar⟩ := barrierRoot hr inside kp
  apply tightBarrier hr inside kp thin (by positivity) bar _ c
  apply le_of_sq_le_sq _ zero_le_one
  apply le_of_mul_le_mul_left _ (show 0 < 1+r by positivity)
  rw [← bar] at limit
  linarith only [limit]

theorem thinPrefix (hr : 0 < r) (inside : |d| < 1-r) (kp : 1 ≤ k)
    (thin : 1-r ≤ 1/1100000000) (cap : k ≤ 5576558169210353185595567867)
    (c : Coordinates d r) : (1-r^2)*c.mu k < 4*k := by
  apply extendedPrefix hr inside kp (by linarith) _ c
  have hp := (abs_nonneg d).trans_lt inside
  have u : (k:ℝ) ≤ 5576558169210353185595567867 := by exact_mod_cast cap
  have s := pow_le_pow_left₀ hp.le thin 5
  have t := mul_le_mul u s (by positivity) (by positivity)
  linarith only [t,thin]

/-- At a failure the barrier root is bounded by the cubic expression
alone. For C ≥ 1 it already dominates the fourth-root condition. -/
theorem sharpFailure (hr : 0 < r) (inside : |d| < 1-r) (kp : 1 ≤ k)
    (c : Coordinates d r) (bad : 4*k ≤ (1-r^2)*c.mu k)
    (one : 1 ≤ y) (bar : (1-r^2)*(y^11)^2 = 4*k)
    (large : 1 ≤ C) (scale : (1-r)*y^4 ≤ C) :
    y < 380000000*C^3 ∧ 2*k < C*(380000000*C^3)^18 := by
  have hp := (abs_nonneg d).trans_lt inside
  have cp : 0 < C := by linarith
  have yp : 0 < y := by linarith
  have small : y < 380000000*C^3 := by
    by_contra! big
    have thin : 1-r ≤ 1/332200000 := by
      apply le_of_mul_le_mul_right _ (show 0 < y^4 by positivity)
      have j := pow_le_pow_right₀ (show 1 ≤ C by linarith) (show 1 ≤ 3 by decide)
      have t := pow_le_pow_right₀ one (show 1 ≤ 4 by decide)
      linarith only [scale,j,t,big,cp]
    have top : 380000000*(1-r)^3*y^11 ≤ 1 := by
      apply le_of_mul_le_mul_right _ yp
      linarith only [big,pow_le_pow_left₀ (by positivity) scale 3]
    exact (tightBarrier hr inside kp thin (by positivity) bar top c).not_ge bad
  refine ⟨small,?_⟩
  linarith only [bar,sq_nonneg ((1-r)*y^11),
    mul_le_mul_of_nonneg_right scale (show 0 ≤ y^18 by positivity),
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ small yp.le (by decide : 18 ≠ (0:ℕ))) cp]

def indexCap (C : ℝ) := ⌈C*(380000000*C^3)^18/2⌉₊

theorem effectiveRegime (hr : 0 < r) (inside : |d| < 1-r) (kp : 1 ≤ k)
    (c : Coordinates d r) (cut : DiskCut c) (large : 1 ≤ C)
    (tail : TailEstimate C) (region : indexCap C ≤ k) :
    (1-r^2)*c.mu k < 4*k := by
  by_contra! bad
  obtain ⟨y,one,bar⟩ := barrierRoot hr inside kp
  have huge : 10^7 ≤ y := by
    by_contra! lt
    have a := Nat.ceil_le.mp region
    have b : (380000000:ℝ) ≤ 380000000*C^3 := by
      linarith only [show 1 ≤ C^3 from one_le_pow₀ large]
    have v := pow_le_pow_left₀ (by norm_num) b 18
    have z := le_mul_of_one_le_left (show 0 ≤ (380000000*C^3)^18 by positivity) large
    linarith only [a,bar,v,z,sq_nonneg (r*y^11),
      pow_le_pow_left₀ (by positivity) lt.le 22]
  have scale := limitAtBarrier hr inside c cut large tail bad huge bar
  have lt := (sharpFailure hr inside kp c bad one bar large scale).2
  have le := Nat.ceil_le.mp region
  linarith only [le,lt]

/-- Compare the real thresholds before taking integer ceilings. -/
theorem savings (large : 1 ≤ C) :
    10^37*(C*(380000000*C^3)^18) < C*(cutoffRoot C)^18 := by
  have cp : 0 < C := by linarith
  have le : 43333222400*C^3 ≤ cutoffRoot C := le_max_right _ _
  have e := pow_le_pow_left₀ (by positivity) le 18
  rw [mul_pow] at e
  rw [mul_pow (380000000:ℝ)]
  linarith only [mul_le_mul_of_nonneg_left e cp.le,show 0 < C*(C^3)^18 by positivity]

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.extendedPrefix
#print axioms EccentricPolya.Ring.thinPrefix
#print axioms EccentricPolya.Ring.sharpFailure
#print axioms EccentricPolya.Ring.effectiveRegime
#print axioms EccentricPolya.Ring.savings

import EccentricPolyaDiskBand
import EccentricPolyaRescale
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 3200000
variable {d r x y C : ℝ} {k : ℕ}

/-- High-frequency estimate only. Use an integer power to avoid rounding
fractional powers at strict thresholds. -/
def TailEstimate (C : ℝ) : Prop :=
  ∀ t : ℝ, 10^24 ≤ t → |Disk.error t|^11 ≤ C^11*t^7

/-- Restriction to the ring and the removed disk. -/
def DiskCut (c : Coordinates d r) : Prop :=
  ∀ t : ℝ, 0 < t → (Disk.count t : ℕ∞) ≤ c.neumannIndex t + Disk.count (r*t)

theorem scaledError (large : 1 ≤ C) (tail : TailEstimate C) (one : 10^7 ≤ y)
    (xp : 0 ≤ x) (top : x ≤ y^11) : |Disk.error x| ≤ C*y^7 := by
  have cp : 0 < C := by linarith
  have yp : 0 < y := by linarith
  rcases le_total x (10^24) with sm|big
  · have h := Disk.boxError xp (10^24) (by decide) (by norm_num at sm ⊢; exact sm)
    push_cast at h
    linarith only [h,pow_le_pow_left₀ (by norm_num) one 7,
      mul_le_mul_of_nonneg_right large (show 0 ≤ y^7 by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : 11 ≠ (0:ℕ)) (by positivity : 0 ≤ C*y^7)
  rw [mul_pow,← pow_mul,show 7*11 = 11*7 from rfl,pow_mul]
  exact (tail x big).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ xp top 7) (by positivity))

theorem barrierRoot (hr : 0 < r) (inside : |d| < 1-r) (kp : 1 ≤ k) :
    ∃ y : ℝ, 1 ≤ y ∧ (1-r^2)*(y^11)^2 = 4*k := by
  have hp := (abs_nonneg d).trans_lt inside
  have ap : 0 < 1-r^2 := by nlinarith
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast kp
  let z := 4*(k:ℝ)/(1-r^2)
  have zone : 1 ≤ z := (le_div_iff₀ ap).mpr (by nlinarith)
  have up : z ≤ (z^11)^2 := by
    rw [← pow_mul]
    simpa using pow_le_pow_right₀ zone (show 1 ≤ 11*2 by decide)
  obtain ⟨y,hy,e⟩ := intermediate_value_Icc zone
    (show ContinuousOn (fun u : ℝ => (u^11)^2) (Icc 1 z) by fun_prop)
    (show z ∈ Icc ((1^11:ℝ)^2) ((z^11)^2) from ⟨by simpa using zone,up⟩)
  exact ⟨y,hy.1,by rw [show (y^11)^2 = z from e]; unfold z; rw [mul_div_cancel₀ _ ap.ne']⟩

/-- Pass to the barrier from below only in the polynomial inequality.
No left-continuity of either counting function is assumed. -/
theorem limitAtBarrier (hr : 0 < r) (inside : |d| < 1-r)
    (c : Coordinates d r) (cut : DiskCut c)
    (large : 1 ≤ C) (tail : TailEstimate C)
    (bad : 4*k ≤ (1-r^2)*c.mu k) (one : 10^7 ≤ y)
    (bar : (1-r^2)*(y^11)^2 = 4*k) : (1-r)*y^4 ≤ C := by
  have hp := (abs_nonneg d).trans_lt inside
  have ap : 0 < 1-r^2 := by nlinarith
  have yp : 0 < y := by linarith
  have xp : 0 < y^11 := by positivity
  let f (t : ℝ) := (1-r^2)*t^2+2*(1-r)*t
  have cf : Continuous f := by unfold f; fun_prop
  have bound (t : ℝ) (ht : t ∈ Ioo 0 (y^11)) : f t ≤ 4*k+2*C*y^7 := by
    have cap : c.neumannIndex t ≤ (k:ℕ∞) := by
      by_contra! h
      have u : c.mu k ≤ t^2 := csInf_le (c.boundedLevels _) ⟨t,ht.1,rfl,h⟩
      have lt := mul_lt_mul_of_pos_left
        (u.trans_lt (pow_lt_pow_left₀ ht.2 ht.1.le (by decide : 2 ≠ (0:ℕ)))) ap
      exact (bar ▸ lt : (1-r^2)*c.mu k < 4*k).not_ge bad
    have gap : Disk.count t ≤ k + Disk.count (r*t) := by
      apply ENat.natCast_le_natCast.mp
      rw [Nat.cast_add]
      exact (cut t ht.1).trans (add_le_add_left cap _)
    have rg : (Disk.count t:ℝ) ≤ k + (Disk.count (r*t):ℝ) := by exact_mod_cast gap
    have a := (abs_le.mp (scaledError large tail one ht.1.le ht.2.le)).1
    have b := (abs_le.mp (scaledError large tail one (mul_nonneg hr.le ht.1.le)
      ((mul_le_of_le_one_left ht.1.le (by linarith : r ≤ 1)).trans ht.2.le))).2
    unfold Disk.error at a b
    unfold f
    linarith only [rg,a,b]
  have e := cf.continuousWithinAt.closure_le
    (show y^11 ∈ closure (Ioo 0 (y^11)) by rw [closure_Ioo xp.ne]; exact right_mem_Icc.mpr xp.le)
    continuousWithinAt_const bound
  unfold f at e
  apply le_of_mul_le_mul_right _ (show 0 < y^7 by positivity)
  linarith only [bar,e]

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.scaledError
#print axioms EccentricPolya.Ring.barrierRoot
#print axioms EccentricPolya.Ring.limitAtBarrier

import EccentricPolyaPrefix
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

variable {r d y C Y : ℝ} {k : ℕ}

/-- Every failed index forces a geometric obstruction at every frequency
y^11 at or above the Pólya threshold. No disk comparison is assumed. -/
theorem failureCost (hr : 0 < r) (inside : |d| < 1-r) (kp : 1 ≤ k)
    (c : Coordinates d r) (bad : 4*k ≤ (1-r^2)*c.mu k)
    (yp : 0 < y) (high : 4*k ≤ (1-r^2)*y^22) :
    y^4/1100000000 < (1-r)*y^4 ∨ y < 43333222400*((1-r)*y^4)^3 := by
  have hp := (abs_nonneg d).trans_lt inside
  by_contra! h
  have thin : 1-r ≤ 1/1100000000 := by
    apply le_of_mul_le_mul_right _ (show 0 < y^4 by positivity)
    linarith only [h.1]
  have top : 43333222400*(1-r)^3*y^11 ≤ 1 := by
    apply le_of_mul_le_mul_right _ yp
    linarith only [h.2]
  have sq := pow_le_pow_left₀ (by positivity) top 2
  have cap : 4*(k:ℝ)*43333222400^2*(1-r)^5 ≤ 1+r := by
    linarith only [mul_le_mul_of_nonneg_right high
      (show 0 ≤ (43333222400:ℝ)^2*(1-r)^5 by positivity),
      mul_le_mul_of_nonneg_left sq (show 0 ≤ 1+r by positivity)]
  exact (polyaPrefix hr inside kp (.inr ⟨thin,cap⟩)).2 c |>.not_ge bad

/-- The only spectral estimate required here is the disk remainder
at the given frequency. One may take y^22 equal to μₖ or the barrier. -/
theorem diskOnly (hr : 0 < r) (inside : |d| < 1-r) (kp : 1 ≤ k)
    (c : Coordinates d r) (bad : 4*k ≤ (1-r^2)*c.mu k)
    (yp : 0 < y) (high : 4*k ≤ (1-r^2)*y^22)
    (disk : (1-r^2)*y^22 + 2*(1-r)*y^11 ≤ 4*k+2*C*y^7)
    (far : 1100000000*C ≤ Y^4) (near : 43333222400*C^3 ≤ Y) :
    y < Y ∧ 2*k < C*Y^18 ∧ 2 < (1-r)*Y^22 := by
  have hp := (abs_nonneg d).trans_lt inside
  have scale : (1-r)*y^4 ≤ C := by
    apply le_of_mul_le_mul_right _ (show 0 < y^7 by positivity)
    linarith only [high,disk]
  have cp : 0 < C := lt_of_lt_of_le (by positivity) scale
  have bound : y < Y := by
    by_contra! big
    have Yp : 0 < Y := lt_of_lt_of_le (by positivity) near
    rcases failureCost hr inside kp c bad yp high with h|h
    · linarith only [h,scale,far,pow_le_pow_left₀ Yp.le big 4]
    · linarith only [h,big,near,pow_le_pow_left₀ (by positivity) scale 3]
  have e : 2*(k:ℝ) ≤ (1-r)*y^22 := by
    linarith only [high,sq_nonneg ((1-r)*y^11)]
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast kp
  refine ⟨bound,?_,?_⟩
  · linarith only [e,mul_le_mul_of_nonneg_right scale (show 0 ≤ y^18 by positivity),
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ bound yp.le (by decide : 18 ≠ (0:ℕ))) cp]
  · linarith only [e,k1,mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ bound yp.le (by decide : 22 ≠ (0:ℕ))) hp]

def cutoffRoot (C : ℝ) := max (√(√(1100000000*C))) (43333222400*C^3)

/-- Uniform over all radii and offsets. The disk estimate is required
only at a putative failed index. -/
theorem uniformDiskRegime (hr : 0 < r) (inside : |d| < 1-r) (kp : 1 ≤ k)
    (c : Coordinates d r) (nonneg : 0 ≤ C)
    (disk : 4*k ≤ (1-r^2)*c.mu k → ∃ y : ℝ, 0 < y ∧
      4*k ≤ (1-r^2)*y^22 ∧ (1-r^2)*y^22 + 2*(1-r)*y^11 ≤ 4*k+2*C*y^7)
    (region : C*(cutoffRoot C)^18 ≤ 2*k ∨ (1-r)*(cutoffRoot C)^22 ≤ 2) :
    (1-r^2)*c.mu k < 4*k := by
  apply lt_of_not_ge
  intro bad
  obtain ⟨y,yp,high,b⟩ := disk bad
  have far : 1100000000*C ≤ (cutoffRoot C)^4 := by
    have h : √(√(1100000000*C)) ≤ cutoffRoot C := le_max_left _ _
    have w := pow_le_pow_left₀ (by positivity) h 4
    rw [show 4 = 2*2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _),
      sq_sqrt (by positivity)] at w
    exact w
  obtain ⟨_,lt,gt⟩ := diskOnly hr inside kp c bad yp high b far (le_max_right _ _)
  exact region.elim lt.not_ge gt.not_ge

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.failureCost
#print axioms EccentricPolya.Ring.diskOnly
#print axioms EccentricPolya.Ring.uniformDiskRegime

import EccentricPolyaThin

namespace EccentricPolya.Thin
set_option maxHeartbeats 2000000

/-- Cancel actual volume before estimating the boundary contribution.
For h ≤ 1/2 this saves a factor 10/3 in the near condition. -/
theorem cancelVolume {h x c B W M : ℝ}
    (p : Partition h x c B W (volume h x) M)
    (hx : 1 ≤ 8*h*x) (hl : W ≤ 8*x) (hx0 : 0 < x)
    (hh : 0 < h) (hh' : h ≤ 1/2) (hc : 0 < c) (hc' : c ≤ 1) (hb : 0 ≤ B)
    (bad : M ≤ volume h x) : 5*c ≤ 48*B*h^3*x := by
  have hp := charge p hx hc hc' hb
  have lo : 3*h*x^2 ≤ 2*volume h x := by
    unfold volume
    linarith only [mul_nonneg (show 0 ≤ 1-2*h by linarith) (show 0 ≤ h*x^2 by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < volume h x by linarith [show 0 < h*x^2 by positivity])
  linarith only [hp, mul_le_mul_of_nonneg_left bad (show 0 ≤ 8*h*x by positivity),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ 8*h*x*c by positivity),
    mul_le_mul_of_nonneg_left lo hc.le]

/-- Far uses the fourth power directly. The index estimate uses the
disk constraint a second time, cutting four more powers from Y. -/
theorem smallerBox {h y k C c B h₀ Y : ℝ} (a : Inputs h y k C c B h₀)
    (hc : 0 < c) (hc' : c ≤ 1) (hb : 0 ≤ B) (h₀p : 0 < h₀) (half : h₀ ≤ 1/2)
    (hy : 1 ≤ Y) (far : C ≤ h₀*Y^4) (near : 48*B*C^3 < 5*c*Y)
    (bad : 4*k ≤ volume h (y^11)) : y < Y ∧ 2*k < C*Y^18 := by
  have hh := a.gap
  have high : 4*k ≤ 2*h*(y^11)^2 := by
    unfold volume at bad
    linarith only [bad,mul_nonneg (sq_nonneg h) (sq_nonneg (y^11))]
  have one : 1 ≤ y := by
    by_contra! small
    have pow : y^22 ≤ 1 := pow_le_one₀ a.root small.le
    linarith only [pow,high,a.index,mul_le_mul_of_nonneg_right a.gap_le (sq_nonneg (y^11))]
  have yp : 0 < y := by linarith
  have scale : h*y^4 ≤ C := by
    apply le_of_mul_le_mul_left _ (show 0 < y^7 by positivity)
    linarith only [a.disk one,bad]
  have bound : y < Y := by
    by_contra! big
    have thin : h ≤ h₀ := by
      apply le_of_mul_le_mul_right _ (show 0 < y^4 by positivity)
      exact scale.trans (far.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) big 4) h₀p.le))
    have freq : 1 ≤ 8*h*y^11 := by
      apply le_of_mul_le_mul_right _ (show 0 < y^11 by positivity)
      linarith only [high,a.angular thin,a.index]
    obtain ⟨W,M,hl,hm,p⟩ := a.cells thin freq
    have bar := cancelVolume p freq hl (by positivity) hh (thin.trans half) hc hc' hb (hm.trans bad)
    have cube := pow_le_pow_left₀ (show 0 ≤ h*y^4 by positivity) scale 3
    linarith only [near,mul_le_mul_of_nonneg_left cube hb,
      mul_le_mul_of_nonneg_right bar yp.le,mul_le_mul_of_nonneg_left big hc.le]
  have cp : 0 < C := lt_of_lt_of_le (by positivity) scale
  refine ⟨bound,?_⟩
  linarith only [high,mul_le_mul_of_nonneg_right scale (show 0 ≤ y^18 by positivity),
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ bound a.root (show 18 ≠ (0:ℕ) by decide)) cp]

end EccentricPolya.Thin
#print axioms EccentricPolya.Thin.smallerBox

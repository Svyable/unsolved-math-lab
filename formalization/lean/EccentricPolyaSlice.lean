import EccentricPolyaPhysical
import EccentricPolyaRectangle
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
namespace EccentricPolya.Shoot
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 2000000

open Dividend
theorem swapBox {a b c d : ℝ} {F : ℝ → ℝ → ℝ}
    (cf : Continuous F.uncurry) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y :=
  intervalIntegral_intervalIntegral_swap
    ((cf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

theorem arc {A : ℝ} (lo : 0 < A) (hi : A ≤ 1+1/4096) :
    (∫ v in (0:ℝ)..65/64, √(A-v^2)) = π*A/4 := by
  have h := Rectangle.area (sqrt_pos.mpr lo)
  let f v := √(A-v^2)
  have c : Continuous f := by unfold f; fun_prop
  have e := smul_integral_comp_mul_left (a:=0) (b:=√A/π) f π
  rw [smul_eq_mul,mul_zero,mul_div_cancel₀ _ pi_pos.ne'] at e
  unfold Rectangle.height at h
  rw [sq_sqrt lo.le] at h
  simp only [f,mul_pow] at e
  rw [h] at e
  have u : √A ≤ 65/64 := by rw [sqrt_le_iff]; constructor <;> linarith
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 (√A)) (c.intervalIntegrable _ _)]
  have z : (∫ v in (√A)..65/64, f v) = 0 := by
    rw [← intervalIntegral.integral_zero (a:=√A) (b:=65/64) (μ:=volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le u] at hv
    exact sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (sqrt_le_iff.mp hv.1).2)
  unfold f at *
  linarith

theorem slice (a e X : ℝ) (hX : 1024 ≤ X)
    (band : ∀ t ∈ Icc (0:ℝ) 1, 1-1/4096 ≤ a+e*t ∧ a+e*t ≤ 1+1/4096) :
    X*(a+e/2)/4+1/4 ≤ ∫ v in (0:ℝ)..65/64, count (fun t => a+e*t) X v := by
  let A t := a+e*t
  let F v t := X/π*√(A t-v^2)
  have cf : Continuous F.uncurry := by unfold F A Function.uncurry; fun_prop
  have ca : Continuous A := by unfold A; fun_prop
  have ac : Continuous (action A X) :=
    continuous_parametric_intervalIntegral_of_continuous' cf 0 1
  have h := physicalQuarter a e X hX band
  rw [intervalIntegral.integral_sub (countIntegrable ca (by norm_num) (by norm_num))
      (ac.intervalIntegrable _ _)] at h
  have ar : (∫ v in (0:ℝ)..65/64, action A X v) = X*(a+e/2)/4 := by
    change (∫ v in (0:ℝ)..65/64, ∫ t in (0:ℝ)..1, F v t) = _
    rw [swapBox cf]
    let g t := X*(a*t+e*t^2/2)/4
    have eq : (∫ t in (0:ℝ)..1, ∫ v in (0:ℝ)..65/64, F v t) =
        ∫ t in (0:ℝ)..1, X*(a+e*t)/4 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      dsimp only [F,A]
      rw [intervalIntegral.integral_const_mul,arc (by linarith [(band t ht).1]) (band t ht).2]
      field_simp
    rw [eq,integral_eq_sub_of_hasDerivAt (f:=g) _ ((by fun_prop : Continuous
      (fun t : ℝ => X*(a+e*t)/4)).intervalIntegrable _ _)]
    · unfold g; ring
    intro t _
    convert ((((hasDerivAt_id' t).const_mul a).add
      ((((hasDerivAt_id' t).pow 2).const_mul e).div_const 2)).const_mul X).div_const 4 using 1
    all_goals first | rfl | ring
  unfold A at ar
  linarith only [ar,h]

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.slice

import EccentricPolyaDistortion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import EccentricPolyaBox
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

variable {k H T : ℝ}
theorem denPos (hk : 0 ≤ k) (kl : k < 1) (x : ℝ) : 0 < den k x := by
  unfold den
  linarith only [sq_pos_of_pos (sub_pos.mpr kl),mul_le_mul_of_nonneg_left (neg_one_le_cos x) hk]

def poisson (k x : ℝ) := (1-k^2)/den k x

theorem winding (hk : 0 ≤ k) (kl : k < 1) (x : ℝ) :
    HasDerivAt (fun t => t-2*arctan (k*sin t/(1+k*cos t))) (poisson k x) x := by
  have h : 0 < 1+k*cos x := by linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos x) hk]
  convert (hasDerivAt_id' x).sub (((((hasDerivAt_sin x).const_mul k).div
    (((hasDerivAt_cos x).const_mul k).const_add 1) h.ne').arctan).const_mul 2) using 1
  all_goals try rfl
  have eq : 1+(k*sin x/(1+k*cos x))^2 = den k x/(1+k*cos x)^2 := by
    unfold den
    field_simp
    linear_combination k^2*(sin_sq_add_cos_sq x)
  simp only [Pi.div_apply]
  rw [eq]
  unfold poisson
  have dp := denPos hk kl x
  field_simp
  unfold den
  linear_combination 2*k^2*(sin_sq_add_cos_sq x)

theorem mean (hk : 0 ≤ k) (kl : k < 1) :
    (∫ t in (0:ℝ)..2*π, poisson k t) = 2*π := by
  have cp : Continuous (poisson k) :=
    continuous_const.div (by unfold den; fun_prop) (fun x => (denPos hk kl x).ne')
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => winding hk kl t) (cp.intervalIntegrable _ _)]
  simp

theorem squareMean (hk : 0 ≤ k) (kl : k < 1) :
    (∫ t in (0:ℝ)..2*π, poisson k t^2) = 2*π*(1+k^2)/(1-k^2) := by
  have h : 0 < 1-k^2 := by nlinarith
  let R t := -2*k*sin t/den k t
  let C := (1+k^2)/(1-k^2)
  have cp : Continuous (poisson k) :=
    continuous_const.div (by unfold den; fun_prop) (fun x => (denPos hk kl x).ne')
  have d x : HasDerivAt R (poisson k x^2-C*poisson k x) x := by
    have dp := denPos hk kl x
    convert ((hasDerivAt_sin x).const_mul (-2*k)).div
      (((hasDerivAt_cos x).const_mul (2*k)).const_add (1+k^2)) dp.ne' using 1
    all_goals try rfl
    unfold C poisson
    change _ = _ / den k x ^ 2
    field_simp
    unfold den
    linear_combination 4*k^2*(sin_sq_add_cos_sq x)
  have j := cp.intervalIntegrable 0 (2*π) (μ:=volume)
  have i : IntervalIntegrable (fun t => poisson k t^2) volume 0 (2*π) :=
    (cp.pow 2).intervalIntegrable _ _
  have e := integral_eq_sub_of_hasDerivAt (fun t _ => d t) (i.sub (j.const_mul C))
  rw [intervalIntegral.integral_sub i (j.const_mul C),intervalIntegral.integral_const_mul,
    mean hk kl] at e
  simp [R] at e
  unfold C at e
  rw [sub_eq_zero.mp e]; ring

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.mean
#print axioms EccentricPolya.Ring.squareMean

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import EccentricPolyaPlane
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

open Complex (I)

def tangent (a H σ y t : ℝ) : ℂ :=
  let w := polar H y t
  σ*((1-(a:ℂ)^2)*w*H/(1+a*w)^2)

theorem mapD {a σ : ℝ} {f : ℝ → ℂ} {v : ℂ} {u : ℝ} (h : HasDerivAt f v u)
    (d : 1+(a:ℂ)*f u ≠ 0) :
    HasDerivAt (fun x => (σ:ℂ)*diskMap a (f x))
      (σ*((1-(a:ℂ)^2)*v/(1+a*f u)^2)) u := by
  convert (((h.add_const (a:ℂ)).div ((h.const_mul (a:ℂ)).const_add 1) d).const_mul (σ:ℂ)) using 1
  all_goals first | rfl | ring

theorem metric {a H σ x : ℝ} (g : Chart a H x) (sg : |σ| = 1) (y t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun u => point a H σ (u,t)) (tangent a H σ y t*I) y ∧
    HasDerivAt (fun u => point a H σ (y,u)) (tangent a H σ y t) t ∧
    0 < ‖tangent a H σ y t‖ ∧
    x^2*‖tangent a H σ y t‖^2 = weight a H x y t := by
  obtain ⟨rp,ru,kl⟩ := radial g ht
  have den' := diskNonzero (a:=a) (by rw [abs_of_nonneg g.ha]; exact g.lt)
    (show ‖polar H y t‖ ≤ 1 by rw [polarNorm]; exact ru)
  have dy : HasDerivAt (fun u => polar H u t) (polar H y t*(H*I)) y := by
    simpa only [polar,mul_one] using (((((hasDerivAt_id' y).const_mul H).ofReal_comp.mul_const I).const_add
      ((H*(t-1):ℝ):ℂ)).cexp)
  have dt : HasDerivAt (polar H y) (polar H y t*H) t := by
    unfold polar
    simpa only [mul_one] using (((((hasDerivAt_id' t).sub_const 1).const_mul H).ofReal_comp.add_const
      (((H*y:ℝ):ℂ)*I)).cexp)
  refine ⟨?_,?_,?_⟩
  · convert mapD (σ:=σ) dy den' using 1
    all_goals first | rfl | unfold tangent; ring
  · convert mapD (σ:=σ) dt den' using 1
    all_goals first | rfl | unfold tangent; ring
  have re : (polar H y t).re = radius H t*cos (H*y) := by
    rw [polar,Complex.exp_add,← Complex.ofReal_exp,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero]
    rfl
  have normD : ‖1+(a:ℂ)*polar H y t‖^2 = den (a*radius H t) (H*y) := by
    rw [sqPlane,den]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
    have j := sqPlane (polar H y t)
    rw [polarNorm] at j; unfold radius at *
    linear_combination -a^2*j+2*a*re
  have ap : 0 < 1-a^2 := by nlinarith [g.ha,g.lt]
  have e : x*‖tangent a H σ y t‖ = speed a H x y t := by
    rw [speedEq g y ht]
    dsimp only [tangent]
    rw [show (1:ℂ)-(a:ℂ)^2 = ((1-a^2:ℝ):ℂ) by push_cast; rfl,
      norm_mul,norm_div,norm_pow,normD,norm_mul,norm_mul,polarNorm,
      Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,sg,abs_of_pos ap,abs_of_pos g.hp]
    unfold radius
    ring
  exact ⟨pos_of_mul_pos_right (e.symm ▸ (mul_pos (mul_pos g.xp g.hp) (exp_pos _) :
    0 < speed a H x y t)) g.xp.le,by rw [← mul_pow,e]; rfl⟩

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.metric

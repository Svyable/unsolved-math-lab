import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace HardyGammaLaplace

/-- Exponential tilting of a gamma law adds the tilt parameter to its rate. -/
theorem integral_gamma_exp_neg_mul {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 ≤ t) :
    ∫ x, exp (-(t*x)) ∂gammaMeasure a r = (r / (r+t))^a := by
  have hrt : 0 < r+t := by positivity
  have hnorm : ∫ x, gammaPDFReal a (r+t) x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (gammaPDFReal_nonneg ha hrt))
      (measurable_gammaPDFReal a (r+t)).aestronglyMeasurable]
    change (∫⁻ x, gammaPDF a (r+t) x).toReal = 1
    rw [lintegral_gammaPDF_eq_one ha hrt, ENNReal.toReal_one]
  have hm : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun x ↦ exp (-(t*x)))]
  have heq (x : ℝ) :
      (gammaPDF a r x).toReal • exp (-(t*x)) =
        (r/(r+t))^a * gammaPDFReal a (r+t) x := by
    have hp : (gammaPDF a r x).toReal = gammaPDFReal a r x :=
      ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x)
    rw [hp, smul_eq_mul]
    unfold gammaPDFReal
    split_ifs with hx
    · have he : exp (-((r+t)*x)) = exp (-(r*x)) * exp (-(t*x)) := by
        rw [← exp_add]
        congr 1
        ring
      rw [div_rpow hr.le hrt.le, he]
      field_simp [ne_of_gt (rpow_pos_of_pos hrt a), ne_of_gt (Gamma_pos_of_pos ha)]
    · simp
  simp_rw [heq]
  rw [integral_const_mul, hnorm, mul_one]

/-- Laplace transform of the square of a standard real Gaussian. -/
theorem integral_gaussian_sq_exp_neg_mul {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, exp (-(t*x^2)) ∂gaussianReal 0 1 = (sqrt (1+2*t))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, mul_assoc]
  have he (x : ℝ) : exp (-x^2 / (2:ℝ)) * exp (-(t*x^2)) =
      exp (-(1/2+t)*x^2) := by
    rw [← exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian]
  have hpos : 0 < 1+2*t := by linarith
  have hs : 0 < sqrt (2*π) := by positivity
  rw [show π / (1/2+t) = (2*π)/(1+2*t) by field_simp,
    sqrt_div (show 0 ≤ 2*π by positivity)]
  field_simp [hs.ne', (sqrt_pos.2 hpos).ne']

/-- Product Laplace law of a weighted sum of independent squared standard Gaussians. -/
theorem integral_weighted_gaussian_sq {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ι → ℝ, exp (-(t * ∑ i, b i * (x i)^2))
      ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1) = ∏ i, (sqrt (1 + 2*(t*b i)))⁻¹ := by
  have he (x : ι → ℝ) :
      exp (-(t * ∑ i, b i * (x i)^2)) = ∏ i, exp (-((t*b i) * (x i)^2)) := by
    rw [← exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (E := fun _ : ι ↦ ℝ)
    (μ := fun _ : ι ↦ gaussianReal 0 1) (fun i x ↦ exp (-((t*b i)*x^2)))]
  exact Finset.prod_congr rfl fun i _ ↦ integral_gaussian_sq_exp_neg_mul (mul_nonneg ht (hb i))

end HardyGammaLaplace

#print axioms HardyGammaLaplace.integral_gamma_exp_neg_mul
#print axioms HardyGammaLaplace.integral_gaussian_sq_exp_neg_mul
#print axioms HardyGammaLaplace.integral_weighted_gaussian_sq

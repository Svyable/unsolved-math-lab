import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

open MeasureTheory Real Set Filter
open scoped Topology

namespace HardyFractional

noncomputable def fractionalKernel (p x t : ℝ) : ℝ :=
  (1 - exp (-(x * t))) * t ^ (-p - 1)

private theorem exp_gap {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 - exp (-t) ∧ 1 - exp (-t) ≤ t ∧ 1 - exp (-t) ≤ 1 := by
  have h := Real.add_one_le_exp (-t)
  have h' : exp (-t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h'' := exp_pos (-t)
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem base_measurable (p : ℝ) : Measurable (fractionalKernel p 1) := by
  unfold fractionalKernel
  fun_prop

theorem integrable_base {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    IntegrableOn (fractionalKernel p 1) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := -p) (by linarith)).1
    refine Integrable.mono h (base_measurable p).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : 0 < t := ht.1
    have hpow := rpow_nonneg ht'.le (-p - 1)
    simp only [fractionalKernel, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (rpow_nonneg ht'.le (-p)),
      abs_of_nonneg (mul_nonneg (exp_gap ht'.le).1 hpow)]
    calc
      _ ≤ t * t ^ (-p - 1) := mul_le_mul_of_nonneg_right (exp_gap ht'.le).2.1 hpow
      _ = _ := by
        conv_lhs => lhs; rw [← rpow_one t]
        rw [← rpow_add ht']
        congr 1
        ring
  · have h := integrableOn_Ioi_rpow_of_lt (a := -p - 1) (c := 1) (by linarith) zero_lt_one
    refine Integrable.mono h (base_measurable p).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    have hpow := rpow_nonneg ht'.le (-p - 1)
    simp only [fractionalKernel, one_mul, Real.norm_eq_abs,
      abs_of_nonneg hpow, abs_of_nonneg (mul_nonneg (exp_gap ht'.le).1 hpow)]
    exact mul_le_of_le_one_left hpow (exp_gap ht'.le).2.2

theorem integral_base {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∫ t in Ioi 0, fractionalKernel p 1 t = Gamma (1 - p) / p := by
  let u := fun t : ℝ ↦ 1 - exp (-t)
  let v := fun t : ℝ ↦ t ^ (-p)
  have hu (t : ℝ) (_ : t ∈ Ioi 0) : HasDerivAt u (exp (-t)) t := by
    have h := (hasDerivAt_id t).neg.exp
    change HasDerivAt ((fun _ : ℝ ↦ (1 : ℝ)) - (fun x : ℝ ↦ exp (-x))) _ t
    simpa only [Pi.neg_apply, id_eq, mul_neg, mul_one, zero_sub, neg_neg] using (hasDerivAt_const t (1 : ℝ)).sub h
  have hv (t : ℝ) (ht : t ∈ Ioi 0) :
      HasDerivAt v ((-p) * t ^ (-p - 1)) t :=
    hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))
  have heq : (fun t ↦ u t * ((-p) * t ^ (-p-1))) =
      fun t ↦ (-p) * fractionalKernel p 1 t := by
    ext t
    simp only [u, fractionalKernel, one_mul]
    ring
  have huv : IntegrableOn (u * (fun t ↦ (-p) * t ^ (-p - 1))) (Ioi 0) := by
    change IntegrableOn (fun t ↦ u t * ((-p) * t ^ (-p-1))) (Ioi 0)
    rw [heq]
    exact (integrable_base hp hp1).const_mul (-p)
  have hG : IntegrableOn (fun t : ℝ ↦ exp (-t) * t ^ (-p)) (Ioi 0) := by
    simpa [show (1 - p) - 1 = -p by ring] using
      (GammaIntegral_convergent (s := 1 - p) (by linarith))
  have hz : Tendsto (u*v) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h : Tendsto (fun t : ℝ ↦ t ^ (1-p)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h' : 0 < 1-p := by linarith
      have h0 := (continuousAt_rpow_const 0 (1-p) (Or.inr h'.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa only [zero_rpow h'.ne'] using h0
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Ioi 0)
      exact mul_nonneg (exp_gap (le_of_lt ht)).1 (rpow_nonneg (le_of_lt ht) _)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Ioi 0)
      change u t * v t ≤ t ^ (1-p)
      calc
        _ ≤ t * t ^ (-p) := mul_le_mul_of_nonneg_right (exp_gap (le_of_lt ht)).2.1
          (rpow_nonneg (le_of_lt ht) _)
        _ = _ := by
          conv_lhs => lhs; rw [← rpow_one t]
          rw [← rpow_add ht]
          congr 1
  have hinf : Tendsto (u*v) atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero' ?_ ?_ (tendsto_rpow_neg_atTop hp)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonneg (exp_gap ht).1 (rpow_nonneg ht _)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_le_of_le_one_left (rpow_nonneg ht _) (exp_gap ht).2.2
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv hG hz hinf
  rw [heq, integral_const_mul, sub_self, zero_sub] at h
  have hg : (∫ t in Ioi 0, exp (-t) * t ^ (-p)) = Gamma (1-p) := by
    rw [Gamma_eq_integral (by linarith : 0 < 1-p), show 1-p-1 = -p by ring]
  change (-p) * (∫ t in Ioi 0, fractionalKernel p 1 t) =
      -(∫ t in Ioi 0, exp (-t) * t ^ (-p)) at h
  rw [hg] at h
  apply (eq_div_iff hp.ne').2
  linarith

private theorem kernel_scale (p : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    fractionalKernel p x t = x ^ (p+1) * fractionalKernel p 1 (x*t) := by
  unfold fractionalKernel
  rw [one_mul, mul_rpow hx.le ht.le]
  calc
    _ = (x^(p+1) * x^(-p-1)) * ((1-exp (-(x*t))) * t^(-p-1)) := by
      rw [← rpow_add hx, show p+1+(-p-1) = 0 by ring, rpow_zero, one_mul]
    _ = _ := by ring

theorem integrable_fractionalKernel {p x : ℝ} (hp : 0 < p) (hp1 : p < 1) (hx : 0 ≤ x) :
    IntegrableOn (fractionalKernel p x) (Ioi 0) := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · have h0 : fractionalKernel p 0 = (0 : ℝ → ℝ) := by
      funext t
      simp [fractionalKernel]
    rw [h0]
    exact integrable_zero _ _ _
  have h : IntegrableOn (fun t ↦ fractionalKernel p 1 (x*t)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff _ 0 hx).2 (by simpa using integrable_base hp hp1)
  refine (h.const_mul (x^(p+1))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (kernel_scale p hx ht).symm

theorem integral_fractionalKernel {p x : ℝ} (hp : 0 < p) (hp1 : p < 1) (hx : 0 ≤ x) :
    ∫ t in Ioi 0, fractionalKernel p x t = (Gamma (1-p)/p) * x^p := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [fractionalKernel, zero_rpow hp.ne']
  calc
    _ = ∫ t in Ioi 0, x^(p+1) * fractionalKernel p 1 (x*t) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ kernel_scale p hx ht
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi _ 0 hx, mul_zero, smul_eq_mul,
        integral_base hp hp1, rpow_add hx, rpow_one]
      field_simp

/-- Scalar square-root representation used by the Hardy half-moment comparison. -/
theorem integral_sqrt_kernel {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Ioi 0, fractionalKernel (1/2) x t = 2 * sqrt π * sqrt x := by
  rw [integral_fractionalKernel (by norm_num : 0 < (1:ℝ)/2) (by norm_num) hx,
    show (1:ℝ) - 1/2 = 1/2 by norm_num, Gamma_one_half_eq, ← sqrt_eq_rpow]
  ring

/-- The square-root integral in the variable used by the directed Hardy quadrature. -/
theorem integral_sqrt_quadrature_kernel {x : ℝ} (hx : 0 ≤ x) :
    ∫ u in Ioi 0, (1 - exp (-(x * u^2))) / u^2 = sqrt π * sqrt x := by
  have hEq : (∫ u in Ioi 0, 2 * ((1 - exp (-(x * u^2))) / u^2)) =
      ∫ t in Ioi 0, fractionalKernel (1/2) x t := by
    rw [← integral_comp_rpow_Ioi_of_pos (g := fractionalKernel (1/2) x) (by norm_num : (0 : ℝ) < 2)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu' : 0 < u := hu
    have hre : (u ^ (2 : ℝ)) ^ (-(1/2:ℝ)-1) = u ^ (-3:ℝ) := by
      rw [← rpow_mul hu'.le]
      norm_num
    change 2 * ((1 - exp (-(x*u^2))) / u^2) =
      (2*u^((2:ℝ)-1)) * fractionalKernel (1/2) x (u^(2:ℝ))
    rw [show (2:ℝ)-1 = 1 by norm_num, rpow_one, fractionalKernel, hre,
      rpow_two, show (-3:ℝ) = -(↑(3:ℕ):ℝ) by norm_num, rpow_neg hu'.le, rpow_natCast]
    field_simp
  rw [integral_const_mul, integral_sqrt_kernel hx] at hEq
  linarith

private noncomputable def laplace {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (t : ℝ) : ℝ := ∫ ω, exp (-(X ω * t)) ∂μ

private theorem integral_kernel_laplace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hXm : Measurable X)
    (hX : ∀ w, 0 ≤ X w) {p t : ℝ} (ht : 0 < t) :
    ∫⁻ w, ENNReal.ofReal (fractionalKernel p (X w) t) ∂μ =
      ENNReal.ofReal ((1 - laplace μ X t) * t ^ (-p-1)) := by
  have hi : Integrable (fun w ↦ exp (-(X w*t))) μ :=
    (integrable_const (1 : ℝ)).mono_nonneg (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ exp_nonneg _)
      (Filter.Eventually.of_forall fun w ↦ exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hX w) ht.le)))
  have hnon : ∀ w, 0 ≤ fractionalKernel p (X w) t :=
    fun w ↦ mul_nonneg (exp_gap (mul_nonneg (hX w) ht.le)).1 (rpow_nonneg ht.le _)
  have hIk : Integrable (fun w ↦ fractionalKernel p (X w) t) μ := by
    unfold fractionalKernel
    exact ((integrable_const 1).sub hi).mul_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hIk (Filter.Eventually.of_forall hnon)]
  unfold fractionalKernel laplace
  rw [integral_mul_const, integral_sub (integrable_const 1) hi]
  simp

private theorem integrated_laplace_gap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hXm : Measurable X)
    (hX : ∀ w, 0 ≤ X w) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (∫⁻ t in Ioi 0, ENNReal.ofReal ((1 - laplace μ X t) * t^(-p-1))) =
      ENNReal.ofReal (Gamma (1-p)/p) * (∫⁻ w, ENNReal.ofReal ((X w)^p) ∂μ) := by
  let C := Gamma (1-p)/p
  have hC : 0 ≤ C := div_nonneg (Gamma_pos_of_pos (by linarith)).le hp.le
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), (∫⁻ w, ENNReal.ofReal (fractionalKernel p (X w) t) ∂μ) :=
      setLIntegral_congr_fun measurableSet_Ioi fun _ ht ↦
        (integral_kernel_laplace hXm hX ht).symm
    _ = ∫⁻ w, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (fractionalKernel p (X w) t)) ∂μ := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      unfold Function.uncurry fractionalKernel
      fun_prop
    _ = ∫⁻ w, ENNReal.ofReal C * ENNReal.ofReal ((X w)^p) ∂μ := by
      apply lintegral_congr
      intro w
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_fractionalKernel hp hp1 (hX w))]
      · rw [integral_fractionalKernel hp hp1 (hX w), ENNReal.ofReal_mul hC]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (exp_gap (mul_nonneg (hX w) (le_of_lt ht))).1 (rpow_nonneg (le_of_lt ht) _)
    _ = _ := lintegral_const_mul _ (by fun_prop)

/-- Laplace-transform order yields the reverse order on every moment of order 0 < p < 1.
    The statement uses extended nonnegative expectations, so no moment finiteness hypothesis is
    needed. For real expectations one additionally checks integrability. -/
theorem fractionalMoment_le_of_laplace_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXm : Measurable X) (hYm : Measurable Y) (hX : ∀ w, 0 ≤ X w) (hY : ∀ w, 0 ≤ Y w)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h : ∀ t > 0, (∫ w, exp (-(X w*t)) ∂μ) ≤ ∫ w, exp (-(Y w*t)) ∂ν) :
    (∫⁻ w, ENNReal.ofReal ((Y w)^p) ∂ν) ≤ ∫⁻ w, ENNReal.ofReal ((X w)^p) ∂μ := by
  have hC : 0 < Gamma (1-p)/p := div_pos (Gamma_pos_of_pos (by linarith)) hp
  apply (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (Gamma (1-p)/p))
    (ne_of_gt (ENNReal.ofReal_pos.mpr hC)) ENNReal.ofReal_ne_top).mp
  rw [← integrated_laplace_gap hXm hX hp hp1, ← integrated_laplace_gap hYm hY hp hp1]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (h t ht) 1) (rpow_nonneg (le_of_lt ht) _))

/-- In particular, the Laplace order compares the Gaussian half-moment
    once the two square-root expectations are integrable. -/
theorem integral_sqrt_le_of_laplace_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXm : Measurable X) (hYm : Measurable Y) (hX : ∀ w, 0 ≤ X w) (hY : ∀ w, 0 ≤ Y w)
    (hXi : Integrable (fun w ↦ sqrt (X w)) μ) (hYi : Integrable (fun w ↦ sqrt (Y w)) ν)
    (h : ∀ t > 0, (∫ w, exp (-(X w*t)) ∂μ) ≤ ∫ w, exp (-(Y w*t)) ∂ν) :
    (∫ w, sqrt (Y w) ∂ν) ≤ ∫ w, sqrt (X w) ∂μ := by
  have hx : 0 ≤ᵐ[μ] (fun w ↦ sqrt (X w)) := Filter.Eventually.of_forall fun _ ↦ sqrt_nonneg _
  have hy : 0 ≤ᵐ[ν] (fun w ↦ sqrt (Y w)) := Filter.Eventually.of_forall fun _ ↦ sqrt_nonneg _
  have h' := fractionalMoment_le_of_laplace_le hXm hYm hX hY
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num) h
  simp_rw [← sqrt_eq_rpow, ← ofReal_integral_eq_lintegral_ofReal hXi hx,
    ← ofReal_integral_eq_lintegral_ofReal hYi hy] at h'
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hx)).mp h'

end HardyFractional

#print axioms HardyFractional.integral_base
#print axioms HardyFractional.integral_fractionalKernel
#print axioms HardyFractional.integral_sqrt_kernel
#print axioms HardyFractional.fractionalMoment_le_of_laplace_le
#print axioms HardyFractional.integral_sqrt_le_of_laplace_le
#print axioms HardyFractional.integral_sqrt_quadrature_kernel

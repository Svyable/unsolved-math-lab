import GammaTail
import GammaLaplace
import FractionalMoment

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators

namespace HardyPinned

private theorem invSqrt_eq_exp {x : ℝ} (hx : 0 < x) :
    (sqrt x)⁻¹ = exp (-(log x)/2) := by
  rw [sqrt_eq_rpow, rpow_def_of_pos hx, ← exp_neg]
  congr 1
  ring

private theorem gammaRate_rpow {S μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    ((2*μ)⁻¹ / ((2*μ)⁻¹+t))^(S/(2*μ)) =
      exp (-((S/μ)*log (1+2*(t*μ)))/2) := by
  have hr : 0 < (2*μ)⁻¹ := by positivity
  have hd : 0 < (2*μ)⁻¹+t := by positivity
  have h1 : 0 < 1+2*(t*μ) := by positivity
  rw [rpow_def_of_pos (div_pos hr hd)]
  congr 1
  have he : (2*μ)⁻¹ / ((2*μ)⁻¹+t) = (1+2*(t*μ))⁻¹ := by
    field_simp
  rw [he, log_inv]
  ring

/-- The pinned spike has the same positive Laplace factor on both sides.
    The quantitative variance correction passes through untouched. -/
theorem pinned_product_laplace_le {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (S μ B m t : ℝ) (hS : 0 < S) (hμ : 0 < μ)
    (hμB : μ ≤ B) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ B) (hmass : ∑ i, b i = S)
    (hmom : ∑ i, b i ^ 2 = S * μ) :
    (sqrt (1 + 2*(t*m)))⁻¹ * (∏ i, (sqrt (1 + 2*(t*b i)))⁻¹) ≤
      ((sqrt (1 + 2*(t*m)))⁻¹ * ((2*μ)⁻¹ / ((2*μ)⁻¹+t))^(S/(2*μ))) *
        exp (-( (2*t)^3 * (∑ i, b i * (b i - μ)^2) / (3*(1+(2*t)*B)^3))/2) := by
  have hlog := HardyGammaTail.logSum_gamma_with_variance Finset.univ b S μ B (2*t)
    hS (by positivity) hμ hμB (fun i _ ↦ hb i) hmass hmom
  have harg (i : ι) : 0 < 1+2*(t*b i) := by have := (hb i).1; positivity
  have hp : (∏ i, (sqrt (1+2*(t*b i)))⁻¹) =
      exp (-(∑ i, log (1+(2*t)*b i))/2) := by
    simp_rw [fun i ↦ invSqrt_eq_exp (harg i)]
    rw [← exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
    simp only [mul_assoc]
  rw [hp, gammaRate_rpow hμ ht]
  have h := exp_le_exp.mpr (show
    -(∑ i, log (1+(2*t)*b i))/2 ≤
      -((S/μ)*log (1+2*(t*μ)))/2 +
        -((2*t)^3 * (∑ i, b i * (b i - μ)^2) / (3*(1+(2*t)*B)^3))/2 by
    have he : (2*t)*μ = 2*(t*μ) := by ring
    rw [he] at hlog
    linarith)
  rw [exp_add] at h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (sqrt (1+2*(t*m)))⁻¹)

private theorem gamma_nonneg_ae (a r : ℝ) :
    ∀ᵐ x ∂gammaMeasure a r, 0 ≤ x := by
  rw [ae_iff]
  have hs : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
  rw [hs, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

private theorem prod_laplace {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [SFinite μ] [SFinite ν]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (t : ℝ) :
    ∫ z : Ω × Ξ, exp (-((X z.1 + Y z.2)*t)) ∂μ.prod ν =
      (∫ x, exp (-(t*X x)) ∂μ) * (∫ y, exp (-(t*Y y)) ∂ν) := by
  have he (z : Ω × Ξ) : exp (-((X z.1 + Y z.2)*t)) =
      exp (-(t*X z.1)) * exp (-(t*Y z.2)) := by
    rw [← exp_add]
    congr 1
    ring
  simp_rw [he]
  exact integral_prod_mul (μ := μ) (ν := ν)
    (fun x ↦ exp (-(t*X x))) (fun y ↦ exp (-(t*Y y)))

/-- For any fractional moment, a pinned Gaussian spike plus a matched gamma tail
is a lower bound for the spike plus the actual Gaussian-square tail. -/
theorem pinned_fractionalMoment_le {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (S μ B m : ℝ) (hS : 0 < S) (hμ : 0 < μ)
    (hμB : μ ≤ B) (hm : 0 ≤ m) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ B)
    (hmass : ∑ i, b i = S) (hmom : ∑ i, b i ^ 2 = S * μ)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((m*z.1^2 + max 0 z.2)^p)
        ∂(gaussianReal 0 1).prod (gammaMeasure (S/(2*μ)) ((2*μ)⁻¹))) ≤
      ∫⁻ z : ℝ × (ι → ℝ), ENNReal.ofReal ((m*z.1^2 + ∑ i, b i*(z.2 i)^2)^p)
        ∂(gaussianReal 0 1).prod (Measure.pi (fun _ : ι ↦ gaussianReal 0 1)) := by
  let a := S/(2*μ)
  let r := (2*μ)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  let : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have htail (z : ι → ℝ) : 0 ≤ ∑ i, b i*(z i)^2 :=
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hb i).1 (sq_nonneg _))
  have hX : Measurable (fun z : ℝ × (ι → ℝ) ↦ m*z.1^2 + ∑ i, b i*(z.2 i)^2) := by
    fun_prop
  have hY : Measurable (fun z : ℝ × ℝ ↦ m*z.1^2 + max 0 z.2) := by fun_prop
  change (∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((m*z.1^2 + max 0 z.2)^p)
        ∂(gaussianReal 0 1).prod (gammaMeasure a r)) ≤ _
  apply HardyFractional.fractionalMoment_le_of_laplace_le hX hY
    (fun z ↦ add_nonneg (mul_nonneg hm (sq_nonneg _)) (htail z.2))
    (fun z ↦ add_nonneg (mul_nonneg hm (sq_nonneg _)) (le_max_left _ _)) hp hp1
  intro t ht
  rw [prod_laplace _ _ (fun x : ℝ ↦ m*x^2) (fun x : ι → ℝ ↦ ∑ i, b i*(x i)^2),
    prod_laplace _ _ (fun x : ℝ ↦ m*x^2) (fun x : ℝ ↦ max 0 x)]
  have hg : (∫ x, exp (-(t * max 0 x)) ∂gammaMeasure a r) = (r/(r+t))^a := by
    rw [← HardyGammaLaplace.integral_gamma_exp_neg_mul ha hr ht.le]
    apply integral_congr_ae
    filter_upwards [gamma_nonneg_ae a r] with x hx
    rw [max_eq_right hx]
  have hpeak (x : ℝ) : t*(m*x^2) = (t*m)*x^2 := by ring
  simp_rw [hpeak]
  rw [HardyGammaLaplace.integral_gaussian_sq_exp_neg_mul (mul_nonneg ht.le hm),
    HardyGammaLaplace.integral_weighted_gaussian_sq b (fun i ↦ (hb i).1) ht.le, hg]
  have hcomp := pinned_product_laplace_le b S μ B m t hS hμ hμB hm ht.le hb hmass hmom
  refine hcomp.trans (mul_le_of_le_one_right ?_ ?_)
  · positivity
  · apply exp_le_one_iff.mpr
    have hvar : 0 ≤ ∑ i, b i*(b i-μ)^2 :=
      Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hb i).1 (sq_nonneg _))
    have hB : 0 ≤ B := hμ.le.trans hμB
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)

/-- The actual finite real square-root expectations, with no integrability assumptions. -/
theorem pinned_sqrt_le {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (S μ B m : ℝ) (hS : 0 < S) (hμ : 0 < μ)
    (hμB : μ ≤ B) (hm : 0 ≤ m) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ B)
    (hmass : ∑ i, b i = S) (hmom : ∑ i, b i ^ 2 = S * μ) :
    (∫ z : ℝ × ℝ, sqrt (m*z.1^2 + max 0 z.2)
        ∂(gaussianReal 0 1).prod (gammaMeasure (S/(2*μ)) ((2*μ)⁻¹))) ≤
      ∫ z : ℝ × (ι → ℝ), sqrt (m*z.1^2 + ∑ i, b i*(z.2 i)^2)
        ∂(gaussianReal 0 1).prod (Measure.pi (fun _ : ι ↦ gaussianReal 0 1)) := by
  let X (z : ℝ × (ι → ℝ)) := m*z.1^2 + ∑ i, b i*(z.2 i)^2
  let Y (z : ℝ × ℝ) := m*z.1^2 + max 0 z.2
  let P := (gaussianReal 0 1).prod (Measure.pi (fun _ : ι ↦ gaussianReal 0 1))
  let Q := (gaussianReal 0 1).prod (gammaMeasure (S/(2*μ)) ((2*μ)⁻¹))
  change (∫ z, sqrt (Y z) ∂Q) ≤ ∫ z, sqrt (X z) ∂P
  have hgauss : Integrable (fun x : ℝ ↦ x^2) (gaussianReal 0 1) := by
    simpa only [id] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have htail : Integrable (fun z : ι → ℝ ↦ ∑ i, b i*(z i)^2)
      (Measure.pi (fun _ : ι ↦ gaussianReal 0 1)) := by
    apply integrable_finsetSum
    intro i _
    exact integrable_comp_eval (μ := fun _ : ι ↦ gaussianReal 0 1) (hgauss.const_mul (b i))
  have hXi : Integrable X P :=
    ((hgauss.const_mul m).comp_fst _).add (htail.comp_snd _)
  have hX0 (z : ℝ × (ι → ℝ)) : 0 ≤ X z :=
    add_nonneg (mul_nonneg hm (sq_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i).1 (sq_nonneg _))
  have hXs : Integrable (fun z ↦ sqrt (X z)) P := by
    apply ((integrable_const 1).add hXi).mono_nonneg
    · dsimp [X]; fun_prop
    · exact Filter.Eventually.of_forall fun z ↦ sqrt_nonneg _
    · exact Filter.Eventually.of_forall fun z ↦ by
        have h₁ := sq_nonneg (sqrt (X z) - 1)
        have h₂ := sq_sqrt (hX0 z)
        change sqrt (X z) ≤ 1 + X z
        nlinarith
  have hXs0 : 0 ≤ᵐ[P] (fun z ↦ sqrt (X z)) := Filter.Eventually.of_forall fun _ ↦ sqrt_nonneg _
  have hYs0 : 0 ≤ᵐ[Q] (fun z ↦ sqrt (Y z)) := Filter.Eventually.of_forall fun _ ↦ sqrt_nonneg _
  have h := pinned_fractionalMoment_le b S μ B m hS hμ hμB hm hb hmass hmom
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  simp_rw [← sqrt_eq_rpow] at h
  change (∫⁻ z, ENNReal.ofReal (sqrt (Y z)) ∂Q) ≤ ∫⁻ z, ENNReal.ofReal (sqrt (X z)) ∂P at h
  have hYs : Integrable (fun z ↦ sqrt (Y z)) Q := by
    refine ⟨?_, (hasFiniteIntegral_iff_ofReal hYs0).2
      (h.trans_lt ((hasFiniteIntegral_iff_ofReal hXs0).1 hXs.2))⟩
    apply Measurable.aestronglyMeasurable
    dsimp [Y]
    fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hYs hYs0,
    ← ofReal_integral_eq_lintegral_ofReal hXs hXs0] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hXs0)).1 h

end HardyPinned

#print axioms HardyPinned.pinned_product_laplace_le


#print axioms HardyPinned.pinned_fractionalMoment_le

#print axioms HardyPinned.pinned_sqrt_le

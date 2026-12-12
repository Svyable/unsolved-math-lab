module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal
open WithLp

namespace HardyPolar

public noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- Separate a radial weight from a homogeneous angular observable. -/
theorem integral_separate (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (w : ℝ → ℝ) (k : ℕ)
    (h : ∀ (r : ℝ), 0 < r → ∀ x : E, f (r • x) = r ^ k * f x) :
    (∫ x, w ‖x‖ * f x ∂μ) =
      (∫ u : sphere (0 : E) 1, f u ∂μ.toSphere) *
      (∫ r : Ioi (0 : ℝ), w r * (r : ℝ)^k ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
  let e := homeomorphUnitSphereProd E
  let g : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun p =>
    f p.1 * (w p.2 * (p.2 : ℝ)^k)
  have hc (x : ({0}ᶜ : Set E)) : g (e x) = w ‖(x : E)‖ * f x := by
    have he (p : sphere (0 : E) 1 × Ioi (0 : ℝ)) :
        ((e.symm p : ({0}ᶜ : Set E)) : E) = (p.2 : ℝ) • (p.1 : E) := by
      simp [e, homeomorphUnitSphereProd]
    have he' := he (e x)
    rw [Homeomorph.symm_apply_apply] at he'
    have hr : ((e x).2 : ℝ) = ‖(x : E)‖ := by
      exact homeomorphUnitSphereProd_apply_snd_coe E x
    have hh := h ((e x).2 : ℝ) (e x).2.property ((e x).1 : E)
    rw [← he', hr] at hh
    dsimp [g]
    rw [hr, hh]
    ring
  calc
    _ = ∫ x : ({0}ᶜ : Set E), w ‖(x : E)‖ * f x ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x : E ↦ w ‖x‖ * f x), restrict_compl_singleton]
    _ = ∫ x : ({0}ᶜ : Set E), g (e x) ∂(μ.comap (↑)) :=
      integral_congr_ae (.of_forall fun x => (hc x).symm)
    _ = ∫ p, g p ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) :=
      μ.measurePreserving_homeomorphUnitSphereProd.integral_comp e.measurableEmbedding g
    _ = _ := integral_prod_mul (fun u : sphere (0 : E) 1 ↦ f u) (fun r : Ioi (0 : ℝ) ↦ w r * (r : ℝ)^k)

@[expose] def radialIntegral (k : ℕ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (- (1 / 2 : ℝ) * r ^ 2)

theorem radialIntegral_eq (k : ℕ) :
    radialIntegral k =
      (1 / 2 : ℝ) ^ (-((k : ℝ) + 1) / 2) * (1 / 2 : ℝ) *
        Real.Gamma (((k : ℝ) + 1) / 2) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold radialIntegral
  simpa only [Real.rpow_natCast, Real.rpow_two] using
    (integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (k : ℝ)) (b := 1/2)
      (by norm_num) (by linarith) (by norm_num))

@[expose] def weight (r : ℝ) : ℝ := Real.exp (- (1 / 2 : ℝ) * r ^ 2)

theorem radial_subtype (n k : ℕ) :
    (∫ r : Ioi (0 : ℝ), weight r * (r : ℝ)^k ∂Measure.volumeIoiPow n) =
      radialIntegral (n+k) := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (by fun_prop : Measurable (fun r : Ioi (0 : ℝ) ↦ Real.toNNReal ((r : ℝ) ^ n)))]
  rw [integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ ↦ Real.toNNReal (r ^ n) • (weight r * r ^ k))]
  unfold radialIntegral
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hr) _), smul_eq_mul, pow_add]
  unfold weight
  ring

/-- Haar normalization cancels between the angular and radial ratios. -/
theorem integral_radial_gaussian_homogeneous (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (k : ℕ)
    (h : ∀ (r : ℝ), 0 < r → ∀ x : E, f (r • x) = r ^ k * f x) :
    (∫ x, weight ‖x‖ * f x ∂μ) =
      (∫ u : sphere (0 : E) 1, f u ∂μ.toSphere) *
        radialIntegral (Module.finrank ℝ E - 1 + k) := by
  rw [integral_separate μ f weight k h, radial_subtype]

theorem radialIntegral_pos (k : ℕ) : 0 < radialIntegral k := by
  rw [radialIntegral_eq]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num))
    (Real.Gamma_pos_of_pos (by positivity))

theorem radialIntegral_ratio (j k : ℕ) :
    radialIntegral (j+k) / radialIntegral j =
      (2 : ℝ)^((k : ℝ)/2) * (Real.Gamma ((((j+k : ℕ) : ℝ)+1)/2) /
        Real.Gamma (((j : ℝ)+1)/2)) := by
  rw [radialIntegral_eq (j+k), radialIntegral_eq j]
  have hG : Real.Gamma (((j : ℝ)+1)/2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp : 0 < (1/2 : ℝ) := by norm_num
  push_cast
  change _ = (2 : ℝ)^((k : ℝ)/2) *
    (Real.Gamma (((j : ℝ)+(k : ℝ)+1)/2) / Real.Gamma (((j : ℝ)+1)/2))
  have he : (2 : ℝ)^((k : ℝ)/2) = (1/2 : ℝ)^(-((k : ℝ)/2)) := by
    rw [Real.rpow_neg hp.le, ← Real.inv_rpow hp.le]
    norm_num
  rw [he]
  have hk : -((j : ℝ) + (k : ℝ) + 1) / 2 =
      -((k : ℝ)/2) + (-((j : ℝ)+1)/2) := by ring
  rw [hk, Real.rpow_add hp]
  field_simp [(Real.rpow_pos_of_pos hp _).ne', hG]

theorem normalized_gaussian_homogeneous
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℝ) (k : ℕ)
    (h : ∀ (r : ℝ), 0 < r → ∀ x : E, f (r • x) = r ^ k * f x) :
    (∫ x, weight ‖x‖ * f x ∂μ) / (∫ x, weight ‖x‖ ∂μ) =
      ((∫ u : sphere (0 : E) 1, f u ∂μ.toSphere) / μ.toSphere.real univ) *
      ((2 : ℝ)^((k : ℝ)/2) *
        (Real.Gamma (((Module.finrank ℝ E : ℝ)+(k : ℝ))/2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ)/2))) := by
  have h0 (r : ℝ) (_ : 0 < r) (x : E) :
      (fun _ : E ↦ (1 : ℝ)) (r • x) = r ^ (0 : ℕ) * (fun _ : E ↦ (1 : ℝ)) x := by simp
  have hd := integral_radial_gaussian_homogeneous μ (fun _ : E ↦ (1 : ℝ)) 0 h0
  simp only [mul_one, Nat.add_zero, integral_const, smul_eq_mul] at hd
  rw [integral_radial_gaussian_homogeneous μ f k h, hd, ← div_mul_div_comm, radialIntegral_ratio]
  have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hc : ((Module.finrank ℝ E - 1 : ℕ) : ℝ)+1 = (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hn
  congr 1
  push_cast
  rw [add_assoc, add_comm (k : ℝ), ← add_assoc, hc]

theorem gaussian_pi_density (ι : Type*) [Fintype ι] :
    Measure.pi (fun _ : ι ↦ gaussianReal 0 1) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (∏ i : ι, gaussianPDFReal 0 1 (x i))) := by
  classical
  apply Measure.pi_eq
  intro S hS
  let f (i : ι) : ℝ → ℝ := (S i).indicator (gaussianPDFReal 0 1)
  have hi (i : ι) : Integrable (f i) := (integrable_gaussianPDFReal 0 1).indicator (hS i)
  have hn (i : ι) (x : ℝ) : 0 ≤ f i x := by
    by_cases h : x ∈ S i
    · simpa only [f, indicator_of_mem h] using gaussianPDFReal_nonneg 0 1 x
    · simp [f, indicator_of_notMem h]
  have hm : MeasurableSet (Set.univ.pi S) := MeasurableSet.univ_pi hS
  rw [withDensity_apply _ hm, ← lintegral_indicator hm]
  have he : (Set.univ.pi S).indicator
      (fun x ↦ ENNReal.ofReal (∏ i : ι, gaussianPDFReal 0 1 (x i))) =
      fun x ↦ ENNReal.ofReal (∏ i : ι, f i (x i)) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi S
    · rw [indicator_of_mem hx]
      simp [f, indicator_of_mem ((Set.mem_univ_pi.mp hx) _)]
    · rw [indicator_of_notMem hx]
      obtain ⟨j,hj⟩ := not_forall.mp (fun hh ↦ hx (Set.mem_univ_pi.mpr hh))
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (show f j (x j) = 0 from indicator_of_notMem hj _),
        ENNReal.ofReal_zero]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal (by simpa only [volume_pi] using
    (Integrable.fintype_prod hi)) (.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦ hn i (x i))]
  rw [integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg (hn i))]
  apply Finset.prod_congr rfl
  intro i _
  simp only [f, integral_indicator (hS i), gaussianReal_apply_eq_integral 0 one_ne_zero]

@[expose] def normalizingConstant (ι : Type*) [Fintype ι] : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι

theorem normalizingConstant_pos (ι : Type*) [Fintype ι] :
    0 < normalizingConstant ι := by
  unfold normalizingConstant
  positivity

theorem stdGaussian_density (ι : Type*) [Fintype ι] :
    stdGaussian (EuclideanSpace ℝ ι) =
      volume.withDensity (fun x : EuclideanSpace ℝ ι ↦
        ENNReal.ofReal (normalizingConstant ι * weight ‖x‖)) := by
  classical
  let d : EuclideanSpace ℝ ι → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (normalizingConstant ι * weight ‖x‖)
  have hd : Measurable d := by unfold d weight; fun_prop
  let T := PiLp.volume_preserving_toLp ι
  have h (x : ι → ℝ) : (∏ i, gaussianPDFReal 0 1 (x i)) =
      normalizingConstant ι * weight ‖toLp 2 x‖ := by
    unfold normalizingConstant weight
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq]
    congr 2
    simp only [← Finset.sum_div, Finset.sum_neg_distrib]
    ring
  rw [← map_pi_eq_stdGaussian, gaussian_pi_density]
  ext S hS
  rw [Measure.map_apply T.measurable hS, withDensity_apply _ (T.measurable hS),
    withDensity_apply _ hS]
  exact (setLIntegral_congr_fun (T.measurable hS) (fun x _ ↦ congrArg ENNReal.ofReal (h x))).trans
    (T.setLIntegral_comp_preimage hS hd)

theorem integral_stdGaussian_eq (ι : Type*) [Fintype ι] (f : EuclideanSpace ℝ ι → ℝ) :
    (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι)) =
      normalizingConstant ι * (∫ x, weight ‖x‖ * f x) := by
  rw [stdGaussian_density]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (by unfold weight; fun_prop :
    Measurable (fun x : EuclideanSpace ℝ ι ↦ Real.toNNReal (normalizingConstant ι * weight ‖x‖)))]
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  have hw : 0 ≤ weight ‖x‖ := by unfold weight; exact (Real.exp_pos _).le
  rw [NNReal.smul_def, Real.coe_toNNReal _ (mul_nonneg (normalizingConstant_pos ι).le hw),
    smul_eq_mul, mul_assoc]

/-- The exact Gaussian-to-spherical moment factorization for integer degree. -/
theorem stdGaussian_homogeneous (ι : Type*) [Fintype ι] [Nonempty ι]
    (f : EuclideanSpace ℝ ι → ℝ) (k : ℕ)
    (h : ∀ (r : ℝ), 0 < r → ∀ x : EuclideanSpace ℝ ι, f (r • x) = r ^ k * f x) :
    (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι)) =
      ((∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, f u ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere) /
        (volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ) *
      ((2 : ℝ)^((k : ℝ)/2) *
        (Real.Gamma (((Fintype.card ι : ℝ)+(k : ℝ))/2) /
        Real.Gamma ((Fintype.card ι : ℝ)/2))) := by
  have hy := integral_stdGaussian_eq ι (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at hy
  have hpos : (∫ x : EuclideanSpace ℝ ι, weight ‖x‖) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hy
    norm_num at hy
  have hh := normalized_gaussian_homogeneous (volume : Measure (EuclideanSpace ℝ ι)) f k h
  rw [finrank_euclideanSpace] at hh
  rw [integral_stdGaussian_eq, ← hh]
  apply (eq_div_iff hpos).2
  rw [mul_right_comm, ← hy, one_mul]

theorem stdGaussian_norm_map_pow (ι : Type*) [Fintype ι] [Nonempty ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : EuclideanSpace ℝ ι →L[ℝ] W) (k : ℕ) :
    (∫ x, ‖A x‖ ^ k ∂stdGaussian (EuclideanSpace ℝ ι)) =
      ((∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, ‖A (u : EuclideanSpace ℝ ι)‖ ^ k
        ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere) /
        (volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ) *
      ((2 : ℝ)^((k : ℝ)/2) *
        (Real.Gamma (((Fintype.card ι : ℝ)+(k : ℝ))/2) /
        Real.Gamma ((Fintype.card ι : ℝ)/2))) := by
  refine stdGaussian_homogeneous ι (fun x ↦ ‖A x‖ ^ k) k ?_
  intro r hr x
  simp [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]

theorem factorial_radial_four (d : ℝ) (hd : 0 < d) :
    (2 : ℝ)^(4 / 2 : ℝ) * (Real.Gamma ((d+4)/2) / Real.Gamma (d/2)) = d*(d+2) := by
  have h0 : d/2 ≠ 0 := (by positivity : 0 < d/2).ne'
  have h1 : d/2+1 ≠ 0 := (by positivity : 0 < d/2+1).ne'
  have hG : Real.Gamma (d/2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [show (4/2 : ℝ) = 2 by norm_num, Real.rpow_two,
    show (d+4)/2 = (d/2+1)+1 by ring,
    Real.Gamma_add_one h1, Real.Gamma_add_one h0]
  field_simp

theorem stdGaussian_radius_moment (ι : Type*) [Fintype ι] [Nonempty ι] (k : ℕ) :
    (∫ x, ‖x‖ ^ k ∂stdGaussian (EuclideanSpace ℝ ι)) =
      (2 : ℝ)^((k : ℝ)/2) *
        (Real.Gamma (((Fintype.card ι : ℝ)+(k : ℝ))/2) /
        Real.Gamma ((Fintype.card ι : ℝ)/2)) := by
  let μ : Measure (EuclideanSpace ℝ ι) := volume
  have hm : μ.toSphere.real univ ≠ 0 := by
    rw [Measure.toSphere_real_apply_univ]
    have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ ι) := Module.finrank_pos
    have hball : 0 < μ.real (ball (0 : EuclideanSpace ℝ ι) 1) :=
      ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
    exact (mul_pos (Nat.cast_pos.mpr hdim) hball).ne'
  have h := stdGaussian_norm_map_pow ι (ContinuousLinearMap.id ℝ _) k
  simp only [ContinuousLinearMap.id_apply] at h
  rw [h]
  have hh (u : sphere (0 : EuclideanSpace ℝ ι) 1) : ‖(u : EuclideanSpace ℝ ι)‖ ^ k = 1 := by
    rw [mem_sphere_zero_iff_norm.mp u.property, one_pow]
  rw [show (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ‖(u : EuclideanSpace ℝ ι)‖ ^ k) =
    fun _ ↦ 1 from funext hh, integral_const, smul_eq_mul, mul_one]
  change μ.toSphere.real univ / μ.toSphere.real univ * _ = _
  rw [div_self hm, one_mul]

/-- Direct interface to the independent coordinate law used by the half-moment bounds. -/
theorem integral_gaussian_pi_to_euclidean (ι : Type*) [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) :
    (∫ x, f (toLp 2 x) ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1)) =
      ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rw [← map_pi_eq_stdGaussian]
  exact (integral_map_equiv (MeasurableEquiv.toLp 2 (ι → ℝ)) f).symm

theorem stdGaussian_radius_mean (ι : Type*) [Fintype ι] [Nonempty ι] :
    (∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ ι)) =
      Real.sqrt 2 * (Real.Gamma (((Fintype.card ι : ℝ)+1)/2) /
      Real.Gamma ((Fintype.card ι : ℝ)/2)) := by
  rw [Real.sqrt_eq_rpow]
  simpa only [pow_one, Nat.cast_one] using stdGaussian_radius_moment ι 1

theorem stdGaussian_radius_four (ι : Type*) [Fintype ι] [Nonempty ι] :
    (∫ x, ‖x‖ ^ (4 : ℕ) ∂stdGaussian (EuclideanSpace ℝ ι)) =
      (Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)+2) := by
  rw [stdGaussian_radius_moment]
  simpa only [Nat.cast_ofNat] using
    factorial_radial_four (Fintype.card ι : ℝ) (Nat.cast_pos.mpr Fintype.card_pos)

theorem integrable_stdGaussian_norm_map_pow (ι : Type*) [Fintype ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : EuclideanSpace ℝ ι →L[ℝ] W) (k : ℕ) :
    Integrable (fun x ↦ ‖A x‖ ^ k) (stdGaussian (EuclideanSpace ℝ ι)) := by
  let μ := stdGaussian (EuclideanSpace ℝ ι)
  have hr : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ k) μ := by
    exact (IsGaussian.memLp_id μ (k : ℝ≥0∞) (by simp)).integrable_norm_pow'
  refine (hr.const_mul (‖A‖ ^ k)).mono' (by fun_prop) ?_
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm x) k

theorem integrable_spherical_norm_map_pow (ι : Type*) [Fintype ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : EuclideanSpace ℝ ι →L[ℝ] W) (k : ℕ) :
    Integrable (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ‖A (u : EuclideanSpace ℝ ι)‖ ^ k)
      (volume : Measure (EuclideanSpace ℝ ι)).toSphere := by
  refine (integrable_const (‖A‖ ^ k)).mono' (by fun_prop) ?_
  apply Filter.Eventually.of_forall
  intro u
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.unit_le_opNorm u (mem_sphere_zero_iff_norm.mp u.property).le) k

end
end HardyPolar

#print axioms HardyPolar.integral_separate
#print axioms HardyPolar.radialIntegral_eq

#print axioms HardyPolar.integral_radial_gaussian_homogeneous

#print axioms HardyPolar.radialIntegral_ratio

#print axioms HardyPolar.normalized_gaussian_homogeneous

#print axioms HardyPolar.gaussian_pi_density

#print axioms HardyPolar.stdGaussian_density

#print axioms HardyPolar.stdGaussian_homogeneous

#print axioms HardyPolar.stdGaussian_norm_map_pow
#print axioms HardyPolar.factorial_radial_four

#print axioms HardyPolar.stdGaussian_radius_moment

#print axioms HardyPolar.integral_gaussian_pi_to_euclidean
#print axioms HardyPolar.stdGaussian_radius_mean
#print axioms HardyPolar.stdGaussian_radius_four

#print axioms HardyPolar.integrable_stdGaussian_norm_map_pow
#print axioms HardyPolar.integrable_spherical_norm_map_pow

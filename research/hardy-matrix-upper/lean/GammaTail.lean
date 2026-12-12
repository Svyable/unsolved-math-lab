import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace HardyGammaTail

/-- The logarithmic kernel with its continuous value at zero. -/
noncomputable def logKernel (z : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, (1 + z * t)⁻¹

theorem logKernel_mul (z : ℝ) (hz : 0 ≤ z) :
    z * logKernel z = Real.log (1 + z) := by
  rcases eq_or_lt_of_le hz with rfl | hz
  · simp
  · unfold logKernel
    simp only [add_comm 1 (z * _), intervalIntegral.mul_integral_comp_mul_add,
      mul_zero, zero_add, mul_one]
    rw [integral_inv_of_pos (by norm_num : (0 : ℝ) < 1)
      (show 0 < z + 1 by positivity), div_one, add_comm z 1]

theorem reciprocal_remainder {x z t : ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    (1 + z * t)⁻¹ =
      (1 + x * t)⁻¹ - t * (z - x) / (1 + x * t)^2 +
      t^2 * (z - x)^2 / ((1 + x * t)^2 * (1 + z * t)) := by
  have hx' : 0 < 1 + x * t := by positivity
  have hz' : 0 < 1 + z * t := by positivity
  field_simp;
  ring


private theorem kernelIntegrable (x : ℝ) (hx : 0 ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ (1 + x * t)⁻¹) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact (by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 + x * t) (Set.Icc 0 1)).inv₀
    (fun t ht ↦ ne_of_gt (by have := ht.1; positivity))

private noncomputable def slope (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t / (1 + x * t)^2

theorem logKernel_tangent {x z M : ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hxM : x ≤ M) (hzM : z ≤ M) :
    logKernel x + (z - x)^2 / (3 * (1 + M)^3) ≤
      logKernel z + (z - x) * slope x := by
  have hM : 0 ≤ M := hx.trans hxM
  have hsl : IntervalIntegrable (fun t : ℝ ↦ t / (1 + x * t)^2)
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuous_id.continuousOn.div (by fun_prop)
      (fun t ht ↦ ne_of_gt (by have := ht.1; positivity))
  let d := (z - x)^2 / (1 + M)^3
  have hh := intervalIntegral.integral_mono_on zero_le_one
    ((kernelIntegrable x hx).add ((continuous_id.pow 2).intervalIntegrable 0 1 |>.const_mul d))
    ((kernelIntegrable z hz).add (hsl.const_mul (z - x)))
    (fun t ht ↦ show (1 + x*t)⁻¹ + d*t^2 ≤
        (1 + z*t)⁻¹ + (z-x)*(t/(1+x*t)^2) from by
      have hx' : 0 < 1 + x*t := by have := ht.1; positivity
      have hz' : 0 < 1 + z*t := by have := ht.1; positivity
      have ht' : 0 ≤ t := ht.1
      have hb (v : ℝ) (hv : 0 ≤ v) (hvM : v ≤ M) : 1 + v*t ≤ 1 + M := by
        have ht1 : t ≤ 1 := ht.2
        nlinarith [mul_nonneg hv (sub_nonneg.mpr ht1)]
      have hp : (1+x*t)^2 * (1+z*t) ≤ (1+M)^3 := by
        rw [show (1+M)^3 = (1+M)^2 * (1+M) by ring]
        exact mul_le_mul (pow_le_pow_left₀ hx'.le (hb x hx hxM) 2)
          (hb z hz hzM) hz'.le (by positivity)
      have hr := div_le_div_of_nonneg_left (show 0 ≤ t^2 * (z-x)^2 by positivity)
        (show 0 < (1+x*t)^2 * (1+z*t) by positivity) hp
      rw [reciprocal_remainder hx hz ht']
      dsimp [d]
      rw [div_mul_eq_mul_div, mul_comm ((z-x)^2) (t^2)]
      linarith [show (z-x)*(t/(1+x*t)^2) = t*(z-x)/(1+x*t)^2 by ring])
  rw [intervalIntegral.integral_add (kernelIntegrable x hx)
      (((continuous_id.pow 2).intervalIntegrable 0 1).const_mul d),
    intervalIntegral.integral_add (kernelIntegrable z hz) (hsl.const_mul (z-x)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hh
  change logKernel x + d * (∫ t in (0 : ℝ)..1, t^2) ≤
    logKernel z + (z-x) * slope x at hh
  rw [integral_pow] at hh
  norm_num at hh
  rw [mul_comm (3 : ℝ), ← div_div]
  simpa only [d, div_eq_mul_inv, one_mul] using hh

/-- Quantitative finite Jensen bound for the logarithmic kernel. -/
theorem logKernel_weighted {ι : Type*} (s : Finset ι) (w z : ι → ℝ) (x M : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i ≤ M)
    (hx : 0 ≤ x) (hxM : x ≤ M)
    (hmass : ∑ i ∈ s, w i = 1) (hmean : ∑ i ∈ s, w i * z i = x) :
    logKernel x + (∑ i ∈ s, w i * (z i - x)^2) / (3 * (1 + M)^3) ≤
      ∑ i ∈ s, w i * logKernel (z i) := by
  have h := Finset.sum_le_sum (fun i hi ↦
    mul_le_mul_of_nonneg_left (logKernel_tangent hx (hz i hi).1 hxM (hz i hi).2)
      (hw i hi))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← mul_div_assoc,
    ← Finset.sum_div, hmass, one_mul] at h
  have hc : ∑ i ∈ s, w i * (z i - x) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmean, hmass, one_mul, sub_self]
  simp only [← mul_assoc, ← Finset.sum_mul, hc, zero_mul, add_zero] at h
  exact h

/-- Quantitative gamma-tail comparison for a nonnegative finite spectrum.
    The third-order term detects unequal positive weights that plain Jensen loses. -/
theorem logSum_gamma_with_variance {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (S μ B c : ℝ) (hS : 0 < S) (hc : 0 ≤ c) (hμ : 0 < μ) (hμB : μ ≤ B)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ B) (hmass : ∑ i ∈ s, b i = S)
    (hmom : ∑ i ∈ s, b i ^ 2 = S * μ) :
    (S / μ) * Real.log (1 + c * μ) +
      c^3 * (∑ i ∈ s, b i * (b i - μ)^2) / (3 * (1 + c * B)^3) ≤
        ∑ i ∈ s, Real.log (1 + c * b i) := by
  have hmean : ∑ i ∈ s, b i / S * (c * b i) = c * μ := by
    calc
      _ = (∑ i ∈ s, b i ^ 2) * (c / S) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by rw [hmom]; field_simp
  have h := logKernel_weighted s (fun i ↦ b i / S) (fun i ↦ c * b i) (c * μ) (c * B)
    (fun i hi ↦ div_nonneg (hb i hi).1 hS.le)
    (fun i hi ↦ ⟨mul_nonneg hc (hb i hi).1, mul_le_mul_of_nonneg_left (hb i hi).2 hc⟩)
    (mul_nonneg hc hμ.le) (mul_le_mul_of_nonneg_left hμB hc)
    (by rw [← Finset.sum_div, hmass, div_self hS.ne']) hmean
  have h' := mul_le_mul_of_nonneg_left h (mul_nonneg hc hS.le)
  have hmain : (c*S) * logKernel (c*μ) = (S/μ) * Real.log (1+c*μ) := by
    rw [← logKernel_mul (c*μ) (mul_nonneg hc hμ.le)]
    field_simp
  have hvar : (c*S) * (∑ i ∈ s, (b i/S) * (c*b i - c*μ)^2) =
      c^3 * (∑ i ∈ s, b i * (b i - μ)^2) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  have hsum : (c*S) * (∑ i ∈ s, (b i/S) * logKernel (c*b i)) =
      ∑ i ∈ s, Real.log (1+c*b i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← logKernel_mul _ (mul_nonneg hc (hb i hi).1)]
    field_simp
  simpa only [mul_add, ← mul_div_assoc, hmain, hvar, hsum] using h'

/-- At positive Laplace parameter equality with the gamma envelope means that all
    positive weights are equal; zeros may be freely appended. -/
theorem logSum_gamma_eq_iff {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (S μ B c : ℝ) (hS : 0 < S) (hc : 0 < c) (hμ : 0 < μ) (hμB : μ ≤ B)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ B) (hmass : ∑ i ∈ s, b i = S)
    (hmom : ∑ i ∈ s, b i ^ 2 = S * μ) :
    (S / μ) * Real.log (1 + c * μ) = ∑ i ∈ s, Real.log (1 + c * b i) ↔
      ∀ i ∈ s, b i = 0 ∨ b i = μ := by
  constructor
  · intro h i hi
    by_contra! hn
    have hv : 0 < b i * (b i - μ)^2 :=
      mul_pos (lt_of_le_of_ne (hb i hi).1 (Ne.symm hn.1)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn.2))
    have hsum : 0 < ∑ j ∈ s, b j * (b j - μ)^2 :=
      hv.trans_le (Finset.single_le_sum (f := fun j ↦ b j * (b j - μ)^2)
        (fun j hj ↦ mul_nonneg (hb j hj).1 (sq_nonneg _)) hi)
    have hcorr : 0 < c^3 * (∑ j ∈ s, b j * (b j - μ)^2) / (3 * (1 + c * B)^3) := by
      have : 0 ≤ B := hμ.le.trans hμB
      positivity
    have hle := logSum_gamma_with_variance s b S μ B c hS hc.le hμ hμB hb hmass hmom
    linarith
  · intro h
    calc
      _ = ∑ i ∈ s, b i * (Real.log (1 + c * μ) / μ) := by
        rw [← Finset.sum_mul, hmass]
        ring
      _ = _ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rcases h i hi with h0 | hflat
        · simp [h0]
        · rw [hflat, mul_div_cancel₀ _ hμ.ne']

end HardyGammaTail

#print axioms HardyGammaTail.logKernel_mul
#print axioms HardyGammaTail.logKernel_weighted
#print axioms HardyGammaTail.logSum_gamma_with_variance
#print axioms HardyGammaTail.logSum_gamma_eq_iff

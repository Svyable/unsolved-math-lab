import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Actual complex moments of translated disks

This proves the continuous Lebesgue-integral moment identity used by the
eccentric Pólya polynomial trial matrices, not an assumption about moments.
The spectral realization, Sobolev min–max and full row arithmetic remain
separate obligations. The polar-coordinate theorem is Mathlib's native
Jacobian change of variables.
-/

noncomputable section
open Set MeasureTheory Complex
open scoped ComplexConjugate

namespace EccentricPolya.DiskMoments

/-- The domain of integration really is the open disk in the Euclidean complex plane. -/
def moment (c : ℝ) (R : ℝ) (i j : ℕ) : ℂ :=
  ∫ z in Metric.ball (c : ℂ) R, z^i * conj z^j

private theorem angularIntegral (i j : ℕ) :
    (∫ t in Ioo (-Real.pi) Real.pi,
      Complex.exp (((i : ℂ) - (j : ℂ)) * Complex.I * t)) =
      if i = j then (2 * Real.pi : ℂ) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  by_cases h : i = j
  · subst j
    simp only [sub_self, zero_mul, Complex.exp_zero]
    simp [intervalIntegral.integral_const, Complex.real_smul]
    <;> ring
  · rw [if_neg h]
    let a : ℂ := ((i : ℂ) - (j : ℂ)) * Complex.I
    change (∫ t in -Real.pi..Real.pi, Complex.exp (a * t)) = 0
    have ha : a ≠ 0 := by
      apply mul_ne_zero _ Complex.I_ne_zero
      exact sub_ne_zero.mpr (by exact_mod_cast h)
    rw [integral_exp_mul_complex ha]
    have hp : Complex.exp (a * Real.pi) = Complex.exp (a * (-Real.pi)) := by
      calc
        _ = Complex.exp (a * (-Real.pi) +
            ((i : ℤ) - (j : ℤ) : ℤ) * (2 * Real.pi * Complex.I)) := by
              congr 1
              dsimp [a]
              push_cast
              ring
        _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [Complex.ofReal_neg, hp, sub_self, zero_div]

private theorem radialIntegral (R : ℝ) (n : ℕ) (hR : 0 ≤ R) :
    (∫ t in Ioo 0 R, (t : ℂ)^n) = (R : ℂ)^(n+1)/(n+1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR]
  simp_rw [← Complex.ofReal_pow]
  rw [intervalIntegral.integral_ofReal, integral_pow]
  push_cast
  simp

private theorem polarMonomial (i j : ℕ) (p : ℝ × ℝ) :
    p.1 • ((Complex.polarCoord.symm p)^i * conj (Complex.polarCoord.symm p)^j) =
    (p.1 : ℂ)^(i+j+1) *
      Complex.exp (((i : ℂ) - (j : ℂ)) * Complex.I * p.2) := by
  have hz : Complex.polarCoord.symm p = (p.1 : ℂ) *
      Complex.exp ((p.2 : ℂ) * Complex.I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have hc : conj (Complex.polarCoord.symm p) = (p.1 : ℂ) *
      Complex.exp (-((p.2 : ℂ) * Complex.I)) := by
    rw [hz, map_mul, ← Complex.exp_conj]
    simp [map_mul, mul_neg]
  rw [hc, hz]
  change (p.1 : ℂ) * (((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))^i *
      ((p.1 : ℂ) * Complex.exp (-((p.2 : ℂ) * Complex.I)))^j) = _
  calc
    _ = (p.1 : ℂ)^(i+j+1) *
        (Complex.exp ((p.2 : ℂ) * Complex.I)^i *
          Complex.exp (-((p.2 : ℂ) * Complex.I))^j) := by
      simp only [mul_pow, pow_add, pow_one]
      ring
    _ = _ := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 2
      ring

/-- Centered monomial moment, including diagonal normalization and exact angular cancellation. -/
theorem centered (R : ℝ) (i j : ℕ) (hR : 0 ≤ R) :
    moment 0 R i j =
      if i = j then (Real.pi : ℂ)*(R : ℂ)^(2*i+2)/(i+1) else 0 := by
  unfold moment
  rw [Complex.ofReal_zero, ← integral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  let s : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi
  let t : Set (ℝ × ℝ) := Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi
  let f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ)^(i+j+1) *
      Complex.exp (((i : ℂ)-(j : ℂ))*Complex.I*p.2)
  change (∫ p in s, p.1 • (Metric.ball (0:ℂ) R).indicator
    (fun z => z^i * conj z^j) (Complex.polarCoord.symm p)) = _
  have hs : MeasurableSet s := measurableSet_Ioi.prod measurableSet_Ioo
  have ht : MeasurableSet t := measurableSet_Ioo.prod measurableSet_Ioo
  have hts : t ⊆ s := fun _ h => ⟨h.1.1,h.2⟩
  calc
    _ = ∫ p in s, t.indicator f p := by
      apply setIntegral_congr_fun hs
      intro p hp
      have hpos : 0 < p.1 := hp.1
      have hb : Complex.polarCoord.symm p ∈ Metric.ball (0:ℂ) R ↔ p ∈ t := by
        change dist (Complex.polarCoord.symm p) 0 < R ↔ _
        rw [dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hpos]
        exact ⟨fun h => ⟨⟨hpos,h⟩,hp.2⟩, fun h => h.1.2⟩
      change p.1 • (Metric.ball (0:ℂ) R).indicator (fun z => z^i * conj z^j)
        (Complex.polarCoord.symm p) = t.indicator f p
      by_cases h : p ∈ t
      · rw [Set.indicator_of_mem (hb.mpr h), Set.indicator_of_mem h]
        exact polarMonomial i j p
      · rw [Set.indicator_of_notMem (fun k => h (hb.mp k)), Set.indicator_of_notMem h, smul_zero]
    _ = ∫ p in t, f p := by rw [setIntegral_indicator ht, inter_eq_right.mpr hts]
    _ = (∫ x in Ioo 0 R, (x : ℂ)^(i+j+1)) *
        (∫ y in Ioo (-Real.pi) Real.pi, Complex.exp (((i : ℂ)-(j : ℂ))*Complex.I*y)) := by
      change (∫ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi,
        (p.1 : ℂ)^(i+j+1) * Complex.exp (((i : ℂ)-(j : ℂ))*Complex.I*p.2)
        ∂(volume.prod volume)) = _
      exact setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (L := ℂ) (fun x : ℝ => (x : ℂ)^(i+j+1))
        (fun y : ℝ => Complex.exp (((i : ℂ)-(j : ℂ))*Complex.I*y))
        (Ioo 0 R) (Ioo (-Real.pi) Real.pi)
    _ = _ := by
      rw [radialIntegral R (i+j+1) hR, angularIntegral]
      by_cases h : i=j
      · subst j
        have he : i+i+1+1 = 2*i+2 := by omega
        rw [he]
        push_cast
        have hn : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
        rw [show (i : ℂ) + (i : ℂ) + 1 + 1 = 2 * ((i : ℂ) + 1) by ring]
        simp only [if_pos rfl]
        field_simp [hn]
        <;> ring
      · simp [h]

/-- Translation of the integrand, proved using invariance of the actual Lebesgue measure. -/
theorem translate (c R : ℝ) (i j : ℕ) :
    moment c R i j = ∫ z in Metric.ball (0:ℂ) R,
      (z+(c:ℂ))^i * (conj z+(c:ℂ))^j := by
  unfold moment
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    ← integral_add_right_eq_self _ (c:ℂ),
    ← integral_indicator Metric.isOpen_ball.measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  have h : z+(c:ℂ) ∈ Metric.ball (c:ℂ) R ↔ z ∈ Metric.ball (0:ℂ) R := by
    simp [Metric.mem_ball, dist_eq_norm]
  by_cases hz : z ∈ Metric.ball (0:ℂ) R
  · rw [Set.indicator_of_mem (h.mpr hz),Set.indicator_of_mem hz]
    simp [map_add]
  · rw [Set.indicator_of_notMem (fun k => hz (h.mp k)), Set.indicator_of_notMem hz]

/-- Actual integrability on each disk of all shifted complex monomials, regardless
of degree, follows from continuity on the compact closed disk. -/
theorem integrableMonomial (c R : ℝ) (i j : ℕ) :
    IntegrableOn (fun z : ℂ => z^i * conj z^j) (Metric.ball (c:ℂ) R) := by
  have hcont : Continuous (fun z : ℂ => z^i * conj z^j) := by fun_prop
  exact (hcont.continuousOn.integrableOn_compact
    (isCompact_closedBall (c:ℂ) R)).mono_set Metric.ball_subset_closedBall

end EccentricPolya.DiskMoments

#print axioms EccentricPolya.DiskMoments.centered
#print axioms EccentricPolya.DiskMoments.translate
#print axioms EccentricPolya.DiskMoments.integrableMonomial

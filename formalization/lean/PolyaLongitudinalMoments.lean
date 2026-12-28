import PolyaSobolevEigenvalue

/-!
# Actual longitudinal moments of the eccentric circular drum

The real and imaginary parts of the first and second translated complex
moments supply the missing longitudinal and mixed moments. The proof
does not approximate the eccentric geometry.
-/
noncomputable section
open Set Filter MeasureTheory Complex
open scoped ComplexConjugate
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)
open HighDimensionalNeumannPolya.ComplexNeumann

private theorem intOnDisk {f : ℂ → ℝ} (hf : Continuous f) (c R : ℝ) :
    IntegrableOn f (Metric.ball (c:ℂ) R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (c:ℂ) R)).mono_set
    Metric.ball_subset_closedBall

theorem diskRealMean (d r : ℝ) (hr : 0≤r) :
    (∫ z in Metric.ball (d:ℂ) r, z.re) = Real.pi*d*r^2 := by
  have h := congrArg Complex.re (DiskMoments.linearFirst d r hr)
  have hi : IntegrableOn (fun z : ℂ => z) (Metric.ball (d:ℂ) r) := by
    simpa using DiskMoments.integrableMonomial d r 1 0
  simp only [DiskMoments.moment,pow_one,pow_zero,mul_one] at h
  rw [← RCLike.re_eq_complex_re,← integral_re hi] at h
  simpa [RCLike.re_eq_complex_re,← Complex.ofReal_mul,← Complex.ofReal_pow] using h

private theorem secondComplex (d r : ℝ) (hr : 0≤r) :
    (∫ z in Metric.ball (d:ℂ) r, z^2) =
      (Real.pi:ℂ)*(d:ℂ)^2*(r:ℂ)^2 := by
  have h := DiskMoments.translated d r 2 0 hr
  simpa [DiskMoments.moment,Finset.sum_range_succ] using h

theorem diskRealSquare (d r : ℝ) (hr : 0≤r) :
    (∫ z in Metric.ball (d:ℂ) r, z.re^2) = Real.pi*d^2*r^2 + Real.pi*r^4/4 := by
  have h := congrArg Complex.re (secondComplex d r hr)
  have hi : IntegrableOn (fun z : ℂ => z^2) (Metric.ball (d:ℂ) r) := by
    simpa using DiskMoments.integrableMonomial d r 2 0
  rw [← RCLike.re_eq_complex_re,← integral_re hi] at h
  have hf : (fun z : ℂ => RCLike.re (z^2)) = fun z => z.re^2-z.im^2 := by
    funext z
    rw [RCLike.re_eq_complex_re,pow_two,Complex.mul_re]
    ring
  rw [hf,integral_sub (intOnDisk (by fun_prop) d r) (intOnDisk (by fun_prop) d r),
    DiskMoments.diskTransverseSquare d r hr] at h
  have hh : ((Real.pi:ℂ)*(d:ℂ)^2*(r:ℂ)^2).re = Real.pi*d^2*r^2 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_mul]
    rfl
  change _ = ((Real.pi:ℂ)*(d:ℂ)^2*(r:ℂ)^2).re at h
  rw [hh] at h
  linarith

theorem diskMixed (d r : ℝ) (hr : 0≤r) :
    (∫ z in Metric.ball (d:ℂ) r, z.re*z.im) = 0 := by
  have h := congrArg Complex.im (secondComplex d r hr)
  have hi : IntegrableOn (fun z : ℂ => z^2) (Metric.ball (d:ℂ) r) := by
    simpa using DiskMoments.integrableMonomial d r 2 0
  rw [← RCLike.im_eq_complex_im,← integral_im hi] at h
  have hf : (fun z : ℂ => RCLike.im (z^2)) = fun z => (2:ℝ)*(z.re*z.im) := by
    funext z
    rw [RCLike.im_eq_complex_im,pow_two,Complex.mul_im]
    ring
  rw [hf,integral_const_mul] at h
  have hh : ((Real.pi:ℂ)*(d:ℂ)^2*(r:ℂ)^2).im = 0 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_mul]
    rfl
  change _ = ((Real.pi:ℂ)*(d:ℂ)^2*(r:ℂ)^2).im at h
  rw [hh] at h
  linarith

/-- All three longitudinal/mixed actual moments in donor coordinates. -/
theorem physicalLongitudinal (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    (∫ x in (domain d r : Set (Point 2)), x (0:Fin 2)) = -Real.pi*d*r^2 ∧
    (∫ x in (domain d r : Set (Point 2)), (x (0:Fin 2))^2) =
      Real.pi*((1-r^4)/4-d^2*r^2) ∧
    (∫ x in (domain d r : Set (Point 2)), x (0:Fin 2)*x (1:Fin 2))=0 := by
  have h0 : (∫ z in DiskMoments.drum d r, z.re) = -Real.pi*d*r^2 := by
    have h := diskRealMean 0 1 (by norm_num)
    rw [Complex.ofReal_zero] at h
    rw [DiskMoments.drumIntegral d r hfit (intOnDisk Complex.continuous_re 0 1),h,diskRealMean d r hr.le]
    ring
  have h1 : (∫ z in DiskMoments.drum d r, z.re^2) = Real.pi*((1-r^4)/4-d^2*r^2) := by
    have h := diskRealSquare 0 1 (by norm_num)
    rw [Complex.ofReal_zero] at h
    rw [DiskMoments.drumIntegral d r hfit (intOnDisk (by fun_prop) 0 1),h,diskRealSquare d r hr.le]
    ring
  have h2 : (∫ z in DiskMoments.drum d r, z.re*z.im) = 0 := by
    have h := diskMixed 0 1 (by norm_num)
    rw [Complex.ofReal_zero] at h
    rw [DiskMoments.drumIntegral d r hfit (intOnDisk (by fun_prop) 0 1),h,diskMixed d r hr.le,sub_self]
  refine ⟨?_,?_,?_⟩
  · rw [transferIntegral]; simpa [Complex.orthonormalBasisOneI_repr_apply] using h0
  · rw [transferIntegral]; simpa [Complex.orthonormalBasisOneI_repr_apply] using h1
  · rw [transferIntegral]; simpa [Complex.orthonormalBasisOneI_repr_apply] using h2

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.diskRealMean
#print axioms EccentricPolya.SobolevTransverse.diskRealSquare
#print axioms EccentricPolya.SobolevTransverse.diskMixed
#print axioms EccentricPolya.SobolevTransverse.physicalLongitudinal

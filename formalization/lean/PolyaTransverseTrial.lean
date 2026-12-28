import PolyaDiskMoments
import EccentricPolyaBridge
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A genuine transverse trial on the eccentric drum

The function y and the constant function form an explicitly integrated
two-dimensional trial space. This is the physical domain, with a closed
inner disk removed. No eigenvalue assertion is made without spectral
min–max identification.
-/

noncomputable section
open Set MeasureTheory Complex
open scoped ComplexConjugate
namespace EccentricPolya.DiskMoments

/-- The eccentric drum with a closed circular hole. -/
def drum (d r : ℝ) : Set ℂ :=
  Metric.ball 0 1 \ Metric.closedBall (d:ℂ) r

private theorem closedBallAE (d r : ℝ) :
    Metric.closedBall (d:ℂ) r =ᵐ[(volume : Measure ℂ)] Metric.ball (d:ℂ) r := by
  have hnull : volume (Metric.sphere (d:ℂ) r) = 0 := Measure.addHaar_sphere volume _ _
  have h : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ Metric.sphere (d:ℂ) r := by
    rw [ae_iff]
    have he : {z : ℂ | ¬ z ∉ Metric.sphere (d:ℂ) r} = Metric.sphere (d:ℂ) r := by
      ext z
      simp
    rw [he]
    exact hnull
  filter_upwards [h] with z hz
  apply propext
  change dist z (d:ℂ) ≤ r ↔ dist z (d:ℂ) < r
  change dist z (d:ℂ) ≠ r at hz
  exact ⟨fun h => lt_of_le_of_ne h hz, le_of_lt⟩

private theorem closedHoleInside {d r : ℝ} (hfit : |d|+r < 1) :
    Metric.closedBall (d:ℂ) r ⊆ Metric.ball (0:ℂ) 1 := by
  intro z hz
  change dist z (d:ℂ) ≤ r at hz
  change dist z 0 < 1
  have h := dist_triangle z (d:ℂ) 0
  have h0 : dist (d:ℂ) 0 = |d| := by simp [dist_eq_norm,Real.norm_eq_abs]
  rw [h0] at h
  linarith

/-- Subtraction over the real open drum, justified by the null circle and
integrability on the actual outer disk. -/
theorem drumIntegral (d r : ℝ) (hfit : |d|+r<1) {f : ℂ → ℝ}
    (hf : IntegrableOn f (Metric.ball (0:ℂ) 1)) :
    (∫ z in drum d r, f z) =
      (∫ z in Metric.ball (0:ℂ) 1, f z) -
      (∫ z in Metric.ball (d:ℂ) r, f z) := by
  unfold drum
  rw [setIntegral_sdiff measurableSet_closedBall hf (closedHoleInside hfit),
    setIntegral_congr_set (closedBallAE d r)]

private theorem intOnDisk {f : ℂ → ℝ} (hf : Continuous f) (c R : ℝ) :
    IntegrableOn f (Metric.ball (c:ℂ) R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (c:ℂ) R)).mono_set
    Metric.ball_subset_closedBall

/-- Actual disk area by the zeroth complex moment. -/
theorem diskArea (c R : ℝ) (hR : 0 ≤ R) :
    (∫ _ in Metric.ball (c:ℂ) R, (1:ℝ)) = Real.pi*R^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa [moment, Finset.sum_range_succ, Complex.ofReal_mul,Complex.ofReal_pow]
    using translated c R 0 0 hR

private theorem conjugateFirst (c R : ℝ) (hR : 0 ≤ R) :
    moment c R 0 1 = (Real.pi : ℂ)*(c : ℂ)*(R : ℂ)^2 := by
  rw [translated c R 0 1 hR]
  norm_num

/-- Actual zero transverse mean on every disk whose center is real. -/
theorem diskTransverseMean (c R : ℝ) (hR : 0 ≤ R) :
    (∫ z in Metric.ball (c:ℂ) R, z.im) = 0 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_zero]
  have h1 : IntegrableOn (fun z : ℂ => z) (Metric.ball (c:ℂ) R) := by
    simpa using integrableMonomial c R 1 0
  have h2 : IntegrableOn (fun z : ℂ => conj z) (Metric.ball (c:ℂ) R) := by
    simpa using integrableMonomial c R 0 1
  calc
    _ = ∫ z in Metric.ball (c:ℂ) R, (z-conj z)/(2*Complex.I) := by
      apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro z _
      exact Complex.im_eq_sub_conj z
    _ = (moment c R 1 0 - moment c R 0 1)/(2*Complex.I) := by
      rw [integral_div,integral_sub h1 h2]
      simp [moment]
    _ = _ := by rw [linearFirst c R hR,conjugateFirst c R hR,sub_self,zero_div]

private theorem momentTwenty (c R : ℝ) (hR : 0 ≤ R) :
    moment c R 2 0 = (Real.pi:ℂ)*(c:ℂ)^2*(R:ℂ)^2 := by
  rw [translated c R 2 0 hR]
  norm_num

private theorem momentTwoBar (c R : ℝ) (hR : 0 ≤ R) :
    moment c R 0 2 = (Real.pi:ℂ)*(c:ℂ)^2*(R:ℂ)^2 := by
  rw [translated c R 0 2 hR]
  norm_num

/-- Exact transverse quadratic mass. Translation in the real direction
does not change this moment. -/
theorem diskTransverseSquare (c R : ℝ) (hR : 0 ≤ R) :
    (∫ z in Metric.ball (c:ℂ) R, z.im^2) = Real.pi*R^4/4 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have ha : IntegrableOn (fun z : ℂ => z*conj z) (Metric.ball (c:ℂ) R) := by
    simpa using integrableMonomial c R 1 1
  have hb : IntegrableOn (fun z : ℂ => z^2) (Metric.ball (c:ℂ) R) := by
    simpa using integrableMonomial c R 2 0
  have hc : IntegrableOn (fun z : ℂ => conj z^2) (Metric.ball (c:ℂ) R) := by
    simpa using integrableMonomial c R 0 2
  have h2a := ha.const_mul (2:ℂ)
  have h2ab : IntegrableOn (fun z : ℂ => 2*(z*conj z)-z^2) (Metric.ball (c:ℂ) R) := by
    rw [show (fun z : ℂ => 2*(z*conj z)-z^2) =
      (fun z : ℂ => 2*(z*conj z))-(fun z : ℂ => z^2) by rfl]
    exact h2a.sub hb
  calc
    _ = ∫ z in Metric.ball (c:ℂ) R, (2*(z*conj z)-z^2-conj z^2)/4 := by
      apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro z _
      change ((z.im^2:ℝ):ℂ) = (2*(z*conj z)-z^2-conj z^2)/4
      rw [Complex.ofReal_pow,Complex.im_eq_sub_conj,div_pow,mul_pow,Complex.I_sq]
      ring
    _ = (2*moment c R 1 1-moment c R 2 0-moment c R 0 2)/4 := by
      rw [integral_div,integral_sub h2ab hc,integral_sub h2a hb, integral_const_mul]
      simp [moment]
    _ = _ := by
      rw [linearMass c R hR,momentTwenty c R hR,momentTwoBar c R hR]
      push_cast
      ring

/-- Actual domain area, zero transverse mean, and exact transverse mass. -/
theorem transverseIntegrals (d r : ℝ) (hr : 0 < r) (hfit : |d|+r<1) :
    (∫ _ in drum d r, (1:ℝ)) = Real.pi*(1-r^2) ∧
    (∫ z in drum d r, z.im) = 0 ∧
    (∫ z in drum d r, z.im^2) = Real.pi*(1-r^4)/4 := by
  constructor
  · have ha := diskArea 0 1 (by norm_num)
    rw [Complex.ofReal_zero] at ha
    rw [drumIntegral d r hfit (intOnDisk continuous_const 0 1),ha,diskArea d r hr.le]
    ring
  constructor
  · have hm := diskTransverseMean 0 1 (by norm_num)
    rw [Complex.ofReal_zero] at hm
    rw [drumIntegral d r hfit (intOnDisk Complex.continuous_im 0 1),hm,diskTransverseMean d r hr.le,sub_self]
  · have hs := diskTransverseSquare 0 1 (by norm_num)
    rw [Complex.ofReal_zero] at hs
    rw [drumIntegral d r hfit (intOnDisk (f := fun z : ℂ => z.im^2) (by fun_prop) 0 1),
      hs,diskTransverseSquare d r hr.le]
    ring

/-- The actual coordinate derivatives of y, so its Dirichlet density is one. -/
theorem transverseDerivatives (z : ℂ) :
    HasDerivAt (fun t : ℝ => (z+(t:ℂ)).im) 0 0 ∧
    HasDerivAt (fun t : ℝ => (z+(t:ℂ)*Complex.I).im) 1 0 := by
  constructor
  · simpa [Complex.add_im] using hasDerivAt_const (0:ℝ) z.im
  · simpa [Complex.add_im,Complex.mul_im] using
      (hasDerivAt_id (0:ℝ)).const_add z.im

/-- Actual transverse Rayleigh quotient at all admissible eccentricities.
This is a trial-function bound only; an eigenvalue theorem requires min-max. -/
theorem transverseRayleigh (d r : ℝ) (hr : 0 < r) (hfit : |d|+r<1) :
    (1-r^2)*(∫ _ in drum d r, (1:ℝ))/(∫ z in drum d r, z.im^2) < 4 := by
  obtain ⟨ha,_,hm⟩ := transverseIntegrals d r hr hfit
  rw [ha,hm]
  have hr1 : r < 1 := by linarith [abs_nonneg d]
  have hq : 0 < 1-r^2 := by nlinarith
  have h4 : 0 < 1-r^4 := by nlinarith [mul_pos hq (show 0 < 1+r^2 by positivity)]
  have hden : 0 < Real.pi*(1-r^4)/4 := by positivity
  apply (div_lt_iff₀ hden).2
  have hgain : 0 < 2*Real.pi*r^2*(1-r^2) := by positivity
  nlinarith only [hgain]

/-- The exact affine transverse trial derivatives. -/
theorem transverseAffineDerivatives (z : ℂ) (a b : ℝ) :
    HasDerivAt (fun t : ℝ => a + b*(z+(t:ℂ)).im) 0 0 ∧
    HasDerivAt (fun t : ℝ => a + b*(z+(t:ℂ)*Complex.I).im) b 0 := by
  obtain ⟨hx,hy⟩ := transverseDerivatives z
  exact ⟨by simpa using (hx.const_mul b).const_add a,
    by simpa using (hy.const_mul b).const_add a⟩

/-- The two-dimensional constant-plus-transverse-coordinate trial is
strictly positive at the Pólya threshold, as actual domain integrals
for every nonzero pair of coefficients. -/
theorem transverseAffineForm (d r a b : ℝ) (hr : 0 < r) (hfit : |d|+r<1)
    (hne : a ≠ 0 ∨ b ≠ 0) :
    0 < 4*(∫ z in drum d r, (a+b*z.im)^2) -
      (1-r^2)*(∫ _ in drum d r, b^2) := by
  obtain ⟨harea,hmean,hmass⟩ := transverseIntegrals d r hr hfit
  have hI {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f (drum d r) :=
    (intOnDisk hf 0 1).mono_set (by
      unfold drum
      simpa only [Complex.ofReal_zero] using
        (sdiff_subset : Metric.ball (0:ℂ) 1 \ Metric.closedBall (d:ℂ) r ⊆ _))
  have h1 : IntegrableOn (fun _ : ℂ => a^2*1) (drum d r) := hI continuous_const
  have h2 : IntegrableOn (fun z : ℂ => (2*a*b)*z.im) (drum d r) :=
    hI (by fun_prop)
  have h3 : IntegrableOn (fun z : ℂ => b^2*z.im^2) (drum d r) :=
    hI (by fun_prop)
  have h12 : IntegrableOn (fun z : ℂ => a^2*1+(2*a*b)*z.im) (drum d r) := by
    rw [show (fun z : ℂ => a^2*1+(2*a*b)*z.im) =
      (fun _ : ℂ => a^2*1)+(fun z : ℂ => (2*a*b)*z.im) by rfl]
    exact h1.add h2
  have hm : (∫ z in drum d r, (a+b*z.im)^2) =
      a^2*(Real.pi*(1-r^2)) + b^2*(Real.pi*(1-r^4)/4) := by
    calc
      _ = ∫ z in drum d r, a^2*1+(2*a*b)*z.im+b^2*z.im^2 := by
        apply integral_congr_ae
        filter_upwards with z
        ring
      _ = _ := by
        rw [integral_add h12 h3, integral_add h1 h2,
          integral_const_mul, integral_const_mul, integral_const_mul,
          harea,hmean,hmass]
        ring
  have he : (∫ _ in drum d r, b^2) = b^2*(Real.pi*(1-r^2)) := by
    calc
      _ = ∫ _ in drum d r, b^2*1 := by simp
      _ = _ := by rw [integral_const_mul,harea]
  have hr1 : r < 1 := by linarith [abs_nonneg d]
  have hq : 0 < 1-r^2 := by nlinarith
  have hV : 0 < Real.pi*(1-r^2) := by positivity
  have hG : 0 < 2*Real.pi*r^2*(1-r^2) := by positivity
  rw [hm,he]
  calc
    _ = a^2*(4*(Real.pi*(1-r^2))) + b^2*(2*Real.pi*r^2*(1-r^2)) := by ring
    _ > 0 := by
      rcases hne with ha|hb
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (sq_pos_of_ne_zero ha) (by positivity))
          (mul_nonneg (sq_nonneg b) hG.le)
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sq_nonneg a) (by positivity))
          (mul_pos (sq_pos_of_ne_zero hb) hG)

/-- The physical transverse trial now needs only the one-mode orthogonality
estimate on its actual L² and Dirichlet integrals. This does not construct
the orthogonality map of a Neumann operator. -/
theorem transverseFirstIndex (d r μ : ℝ) (hr : 0 < r) (hfit : |d|+r<1)
    (P : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (gap : ∀ a b : ℝ, P (a,b) = 0 →
      μ*(∫ z in drum d r, (a+b*z.im)^2) ≤ ∫ _ in drum d r, b^2) :
    (1-r^2)*μ < 4 := by
  obtain ⟨⟨a,b⟩,hne,hker⟩ := Analytic.escape P (by simp [Module.finrank_prod])
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact hne (by rw [h.1,h.2]; rfl)
  have hform := transverseAffineForm d r a b hr hfit hab
  have hm : 0 ≤ ∫ z in drum d r, (a+b*z.im)^2 :=
    integral_nonneg fun z => sq_nonneg _
  have hr1 : r < 1 := by linarith [abs_nonneg d]
  have hw : 0 ≤ 1-r^2 := by nlinarith
  apply lt_of_not_ge
  intro hbad
  have hlo := mul_le_mul_of_nonneg_right hbad hm
  have hhi := mul_le_mul_of_nonneg_left (gap a b hker) hw
  linarith only [hform,hlo,hhi]

end EccentricPolya.DiskMoments

#print axioms EccentricPolya.DiskMoments.drumIntegral
#print axioms EccentricPolya.DiskMoments.diskArea
#print axioms EccentricPolya.DiskMoments.diskTransverseMean
#print axioms EccentricPolya.DiskMoments.diskTransverseSquare
#print axioms EccentricPolya.DiskMoments.transverseIntegrals
#print axioms EccentricPolya.DiskMoments.transverseDerivatives
#print axioms EccentricPolya.DiskMoments.transverseRayleigh

#print axioms EccentricPolya.DiskMoments.transverseAffineDerivatives
#print axioms EccentricPolya.DiskMoments.transverseAffineForm

#print axioms EccentricPolya.DiskMoments.transverseFirstIndex

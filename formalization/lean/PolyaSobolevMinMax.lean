import PolyaSobolevTransverse
import Mathlib.Tactic

/-!
# Exact native complex two-dimensional transverse min–max trial

Both coefficients range over the complex field, as required by the donor's
variational levels. The weak Sobolev functions are actual native graph
elements from the preceding module. Native inner products are evaluated
using their almost-everywhere representatives.
-/

noncomputable section
set_option maxHeartbeats 5000000
open Set Filter MeasureTheory TopologicalSpace Complex
open scoped ENNReal InnerProductSpace Distributions ComplexConjugate
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)
open HighDimensionalNeumannPolya.ComplexNeumann

/-- An exact native mass pairing for two actual real representatives. -/
theorem massOfRepresentatives {Ω : Opens (Point 2)} (u v : Sobolev Ω)
    (f g : Point 2 → ℝ)
    (hf : ∀ᵐ x ∂(volume.restrict (Ω : Set (Point 2))), value Ω u x = (f x:ℂ))
    (hg : ∀ᵐ x ∂(volume.restrict (Ω : Set (Point 2))), value Ω v x = (g x:ℂ)) :
    mass u v = ((∫ x in (Ω : Set (Point 2)), f x*g x :ℝ):ℂ) := by
  rw [mass,MeasureTheory.L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hf,hg] with x hx hy
  simp [RCLike.inner_apply,hx,hy,mul_comm]

/-- Exact native gradient pairing for actual real representatives. -/
theorem energyOfRepresentatives {Ω : Opens (Point 2)} (u v : Sobolev Ω)
    (f g : Fin 2 → Point 2 → ℝ)
    (hf : ∀ i, ∀ᵐ x ∂(volume.restrict (Ω : Set (Point 2))),
      gradient Ω u i x = (f i x:ℂ))
    (hg : ∀ i, ∀ᵐ x ∂(volume.restrict (Ω : Set (Point 2))),
      gradient Ω v i x = (g i x:ℂ)) :
    energy u v = ∑ i : Fin 2, (((∫ x in (Ω : Set (Point 2)), f i x*g i x):ℝ):ℂ) := by
  rw [energy,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [MeasureTheory.L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hf i,hg i] with x hx hy
  simp [RCLike.inner_apply,hx,hy,mul_comm]

private theorem massCC (d r : ℝ) (hr : 0 < r) (hfit : |d|+r<1) :
    mass (constantTrial d r) (constantTrial d r) = ((Real.pi*(1-r^2):ℝ):ℂ) := by
  rw [massOfRepresentatives _ _ (fun _=>1) (fun _=>1)
    (constantValue d r) (constantValue d r)]
  simp [(physicalIntegrals d r hr hfit).1]

private theorem massCY (d r : ℝ) (hr : 0 < r) (hfit : |d|+r<1) :
    mass (constantTrial d r) (transverseTrial d r) = 0 := by
  rw [massOfRepresentatives _ _ (fun _=>1) (fun x=>x 1)
    (constantValue d r) (transverseValue d r)]
  simp [(physicalIntegrals d r hr hfit).2.1]

private theorem massYC (d r : ℝ) (hr : 0 < r) (hfit : |d|+r<1) :
    mass (transverseTrial d r) (constantTrial d r) = 0 := by
  rw [massOfRepresentatives _ _ (fun x=>x 1) (fun _=>1)
    (transverseValue d r) (constantValue d r)]
  simp [(physicalIntegrals d r hr hfit).2.1]

private theorem massYY (d r : ℝ) (hr : 0 < r) (hfit : |d|+r<1) :
    mass (transverseTrial d r) (transverseTrial d r) =
      ((Real.pi*(1-r^4)/4:ℝ):ℂ) := by
  rw [massOfRepresentatives _ _ (fun x=>x 1) (fun x=>x 1)
    (transverseValue d r) (transverseValue d r)]
  simp [← pow_two, (physicalIntegrals d r hr hfit).2.2]

private theorem energyCC (d r : ℝ) :
    energy (constantTrial d r) (constantTrial d r) = 0 := by
  rw [energyOfRepresentatives _ _ (fun _ _=>0) (fun _ _=>0)
    (constantGradient d r) (constantGradient d r)]
  simp

private theorem energyCY (d r : ℝ) :
    energy (constantTrial d r) (transverseTrial d r) = 0 := by
  rw [energyOfRepresentatives _ _ (fun _ _=>0) (fun i _=>if i=1 then 1 else 0)
    (constantGradient d r) (transverseGradient d r)]
  simp

private theorem energyYC (d r : ℝ) :
    energy (transverseTrial d r) (constantTrial d r) = 0 := by
  rw [energyOfRepresentatives _ _ (fun i _=>if i=1 then 1 else 0) (fun _ _=>0)
    (transverseGradient d r) (constantGradient d r)]
  simp

private theorem energyYY (d r : ℝ) (hr : 0 < r) (hfit : |d|+r<1) :
    energy (transverseTrial d r) (transverseTrial d r) = ((Real.pi*(1-r^2):ℝ):ℂ) := by
  rw [energyOfRepresentatives _ _ (fun i _=>if i=1 then 1 else 0)
    (fun i _=>if i=1 then 1 else 0) (transverseGradient d r) (transverseGradient d r)]
  have hv := (physicalIntegrals d r hr hfit).1
  simp at hv
  simp [Fin.sum_univ_two,hv]

/-- Complex linear combination of the actual two Sobolev trial functions. -/
def trial (d r : ℝ) : (ℂ × ℂ) →ₗ[ℂ] Sobolev (domain d r) :=
  (LinearMap.fst ℂ ℂ ℂ).smulRight (constantTrial d r) +
    (LinearMap.snd ℂ ℂ ℂ).smulRight (transverseTrial d r)

private theorem trial_apply (d r : ℝ) (p : ℂ × ℂ) :
    trial d r p = p.1 • constantTrial d r + p.2 • transverseTrial d r := rfl

/-- Exact complex trial mass, with no real-only subspace shortcut. -/
theorem trialMass (d r : ℝ) (hr : 0 < r) (hfit : |d|+r<1) (p : ℂ × ℂ) :
    massSq (trial d r p) =
      ‖p.1‖^2*(Real.pi*(1-r^2)) + ‖p.2‖^2*(Real.pi*(1-r^4)/4) := by
  unfold massSq mass
  rw [trial_apply]
  have hcc := massCC d r hr hfit
  have hcy := massCY d r hr hfit
  have hyc := massYC d r hr hfit
  have hyy := massYY d r hr hfit
  simp only [mass] at hcc hcy hyc hyy
  simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right]
  rw [hcc,hcy,hyc,hyy]
  simp [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.sq_norm,Complex.normSq_apply]
  simp only [← Complex.ofReal_pow,Complex.ofReal_re]
  ring

/-- Exact complex trial Dirichlet energy. -/
theorem trialEnergy (d r : ℝ) (hr : 0 < r) (hfit : |d|+r<1) (p : ℂ × ℂ) :
    energySq (trial d r p) = ‖p.2‖^2*(Real.pi*(1-r^2)) := by
  unfold energySq energy
  rw [trial_apply]
  have hcc := energyCC d r
  have hcy := energyCY d r
  have hyc := energyYC d r
  have hyy := energyYY d r hr hfit
  simp only [energy] at hcc hcy hyc hyy
  simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right]
  rw [hcc,hcy,hyc,hyy]
  simp [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.sq_norm,Complex.normSq_apply]
  simp only [← Complex.ofReal_pow,Complex.ofReal_re]
  ring

private theorem positiveCoeffs (d r : ℝ) (hr : 0 < r) (hfit : |d|+r<1) :
    0 < Real.pi*(1-r^2) ∧ 0 < Real.pi*(1-r^4)/4 := by
  have hr1 : r<1 := by linarith [abs_nonneg d]
  have hq : 0 < 1-r^2 := by nlinarith
  have h4 : 0 < 1-r^4 := by nlinarith [mul_pos hq (show 0<1+r^2 by positivity)]
  exact ⟨by positivity,by positivity⟩

private theorem trialInjective (d r : ℝ) (hr : 0 < r) (hfit : |d|+r<1) :
    Function.Injective (trial d r) := by
  obtain ⟨hv,hy⟩ := positiveCoeffs d r hr hfit
  have hker (p : ℂ × ℂ) (hp : trial d r p = 0) : p=0 := by
    have h := trialMass d r hr hfit p
    have hzero : massSq (0 : Sobolev (domain d r)) = 0 := by simp [massSq_eq_norm_sq]
    rw [hp,hzero] at h
    have h1 : p.1=0 := by
      by_contra hne
      have hpos := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) hv
      have hn := mul_nonneg (sq_nonneg ‖p.2‖) hy.le
      linarith
    have h2 : p.2=0 := by
      by_contra hne
      have hpos := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) hy
      have hn := mul_nonneg (sq_nonneg ‖p.1‖) hv.le
      linarith
    exact Prod.ext h1 h2
  intro p q h
  exact sub_eq_zero.mp (hker (p-q) (by rw [map_sub,h,sub_self]))

/-- The actual two-dimensional complex weak Sobolev trial space gives a
strict native variational level bound at j=1, with no extra spectral
premise and no assumed positivity of a proposed trial matrix. -/
theorem actualVariationalFirst (d r : ℝ) (hr : 0 < r) (hfit : |d|+r<1) :
    variationalLevel (domain d r) 1 < ENNReal.ofReal (4/(1-r^2)) := by
  let E : ℝ := 4/(1-r^2)
  have hr1 : r<1 := by linarith [abs_nonneg d]
  have hq : 0 < 1-r^2 := by nlinarith
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨hv,hy⟩ := positiveCoeffs d r hr hfit
  have hgain : 0 < E*(Real.pi*(1-r^4)/4) - Real.pi*(1-r^2) := by
    apply sub_pos.mpr
    have hR := DiskMoments.transverseRayleigh d r hr hfit
    obtain ⟨ha,_,hm⟩ := DiskMoments.transverseIntegrals d r hr hfit
    rw [ha,hm] at hR
    have h' := (div_lt_iff₀ hy).mp hR
    dsimp [E]
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀ hq).2 (by linarith)
  let T := trial d r
  let S := LinearMap.range T
  let : FiniteDimensional ℂ S := LinearMap.finiteDimensional_range T
  have hdim : Module.finrank ℂ S = 1+1 := by
    dsimp [S]
    rw [LinearMap.finrank_range_of_inj (trialInjective d r hr hfit)]
    simp [Module.finrank_prod]
  apply variationalLevel_lt_of_positive_subspace hE S hdim
  intro u hu
  obtain ⟨p,hp⟩ := u.property
  have hne : p≠0 := by
    intro hz
    apply hu
    apply Subtype.ext
    rw [← hp,hz,map_zero]
    rfl
  change 0 < positiveForm E (u : Sobolev (domain d r))
  rw [← hp]
  change 0 < E*massSq (trial d r p) - energySq (trial d r p)
  rw [trialMass d r hr hfit,trialEnergy d r hr hfit]
  have heq : E*(‖p.1‖^2*(Real.pi*(1-r^2)) + ‖p.2‖^2*(Real.pi*(1-r^4)/4)) -
      ‖p.2‖^2*(Real.pi*(1-r^2)) =
      ‖p.1‖^2*(E*(Real.pi*(1-r^2))) +
      ‖p.2‖^2*(E*(Real.pi*(1-r^4)/4)-Real.pi*(1-r^2)) := by ring
  rw [heq]
  by_cases hp1 : p.1=0
  · have hp2 : p.2 ≠ 0 := fun h => hne (Prod.ext hp1 h)
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sq_nonneg _) (mul_nonneg hE.le hv.le))
      (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hp2)) hgain)
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hp1)) (mul_pos hE hv))
      (mul_nonneg (sq_nonneg _) hgain.le)

end EccentricPolya.SobolevTransverse

#print axioms EccentricPolya.SobolevTransverse.massOfRepresentatives
#print axioms EccentricPolya.SobolevTransverse.energyOfRepresentatives
#print axioms EccentricPolya.SobolevTransverse.trialMass
#print axioms EccentricPolya.SobolevTransverse.trialEnergy
#print axioms EccentricPolya.SobolevTransverse.actualVariationalFirst

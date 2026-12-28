import PolyaSobolevEigenvalue

/-!
# Quantitative first-index margin

The exact same two native Sobolev trial vectors already give a stronger
bound than strictness at the Pólya threshold. No new trial is chosen.
-/

noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped ENNReal
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)
open HighDimensionalNeumannPolya
open HighDimensionalNeumannPolya.ComplexNeumann

private theorem improvedVariational (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1)
    (E : ℝ) (hE : 4/(1+r^2)<E) :
    variationalLevel (domain d r) 1 < ENNReal.ofReal E := by
  have hr1 : r<1 := by linarith [abs_nonneg d]
  have hq : 0<1-r^2 := by nlinarith
  have hv : 0<Real.pi*(1-r^2) := by positivity
  have hw : 0<Real.pi*(1-r^4)/4 := by
    have : 0<1-r^4 := by nlinarith [mul_pos hq (show 0<1+r^2 by positivity)]
    positivity
  have hE0 : 0<E := (by positivity : 0<4/(1+r^2)).trans hE
  have heq : (4/(1+r^2))*(Real.pi*(1-r^4)/4) = Real.pi*(1-r^2) := by
    field_simp
    ring
  have hgain : 0<E*(Real.pi*(1-r^4)/4)-Real.pi*(1-r^2) := by
    rw [← heq]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right hE hw)
  have hpos (p : ℂ × ℂ) (hp : p≠0) : 0<positiveForm E (trial d r p) := by
    change 0<E*massSq (trial d r p)-energySq (trial d r p)
    rw [trialMass d r hr hfit,trialEnergy d r hr hfit]
    have h : E*(‖p.1‖^2*(Real.pi*(1-r^2))+‖p.2‖^2*(Real.pi*(1-r^4)/4)) -
      ‖p.2‖^2*(Real.pi*(1-r^2)) =
      ‖p.1‖^2*(E*(Real.pi*(1-r^2))) +
      ‖p.2‖^2*(E*(Real.pi*(1-r^4)/4)-Real.pi*(1-r^2)) := by ring
    rw [h]
    by_cases h1 : p.1=0
    · have h2 : p.2≠0 := fun h2 => hp (Prod.ext h1 h2)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (mul_nonneg hE0.le hv.le))
        (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr h2)) hgain)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr h1)) (mul_pos hE0 hv))
        (mul_nonneg (sq_nonneg _) hgain.le)
  let T := trial d r
  have hker (p : ℂ × ℂ) (hp : T p=0) : p=0 := by
    by_contra h
    have hh := hpos p h
    change 0<positiveForm E (T p) at hh
    rw [hp] at hh
    simp [positiveForm,massSq_eq_norm_sq,energySq_eq_norm_sq] at hh
  have hinj : Function.Injective T := by
    intro p q hp
    exact sub_eq_zero.mp (hker (p-q) (by rw [map_sub,hp,sub_self]))
  let S := LinearMap.range T
  let : FiniteDimensional ℂ S := LinearMap.finiteDimensional_range T
  have hdim : Module.finrank ℂ S = 1+1 := by
    dsimp [S]
    rw [LinearMap.finrank_range_of_inj hinj]
    simp [Module.finrank_prod]
  apply variationalLevel_lt_of_positive_subspace hE0 S hdim
  intro v hv
  obtain ⟨p,hp⟩ := v.property
  have hn : p≠0 := by
    intro h
    apply hv
    apply Subtype.ext
    rw [← hp,h,map_zero]
    rfl
  change 0<positiveForm E (v : Sobolev (domain d r))
  rw [← hp]
  exact hpos p hn

/-- Sharper actual first eigenvalue bound, uniform over eccentricity. -/
theorem firstEigenvalueMargin (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    (admissibleDomain d r hr hfit).mu 1 ≤ 4/(1+r^2) := by
  by_contra! h
  have hv := improvedVariational d r hr hfit _ h
  have he := (admissibleDomain d r hr hfit).variationalLevel_eq_mu (by decide) 1
  change variationalLevel (domain d r) 1 =
    ENNReal.ofReal ((admissibleDomain d r hr hfit).mu 1) at he
  rw [he] at hv
  exact (lt_irrefl _ hv)

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.firstEigenvalueMargin

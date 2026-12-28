import HighDimensionalNeumannPolya.ComplexVariational
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PolyaTransverseTrial
import Mathlib.Tactic

/-!
# Transverse trials in the donor's native complex weak Sobolev graph

No replacement spectral model is introduced. The Euclidean plane coordinates
are the orthonormal representation of the complex plane. The real Lipschitz
integration-by-parts theorem of the He–Tang–Wang development is used to
construct actual elements of its complex weak Sobolev graph.
-/

noncomputable section
set_option maxHeartbeats 5000000
open Set Filter MeasureTheory TopologicalSpace Complex
open scoped ENNReal InnerProductSpace Distributions

namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)
open HighDimensionalNeumannPolya.ComplexNeumann

/-- Orthogonal representation (real, imaginary) of the complex plane. -/
abbrev repr : ℂ ≃ₗᵢ[ℝ] Point 2 := Complex.orthonormalBasisOneI.repr

/-- Precisely the eccentric drum, transported isometrically to donor coordinates. -/
def domain (d r : ℝ) : Opens (Point 2) :=
  ⟨repr.symm ⁻¹' DiskMoments.drum d r,
    (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).preimage repr.symm.continuous⟩

/-- Integrals in the actual donor domain equal integrals on the original complex drum. -/
theorem transferIntegral (d r : ℝ) (f : Point 2 → ℝ) :
    (∫ x in (domain d r : Set (Point 2)), f x) =
      ∫ z in DiskMoments.drum d r, f (repr z) := by
  have hs : MeasurableSet (DiskMoments.drum d r) :=
    (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measurableSet
  have hmp := Complex.orthonormalBasisOneI.measurePreserving_repr
  rw [← integral_indicator (domain d r).isOpen.measurableSet,
    ← hmp.integral_comp repr.toHomeomorph.measurableEmbedding,
    ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with z
  have hmem : repr z ∈ (domain d r : Set (Point 2)) ↔ z ∈ DiskMoments.drum d r := by
    change repr.symm (repr z) ∈ DiskMoments.drum d r ↔ _
    rw [LinearIsometryEquiv.symm_apply_apply]
  by_cases h : z ∈ DiskMoments.drum d r
  · rw [Set.indicator_of_mem (hmem.mpr h),Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (fun k => h (hmem.mp k)), Set.indicator_of_notMem h]

private theorem domain_subset (d r : ℝ) :
    (domain d r : Set (Point 2)) ⊆ Metric.ball 0 1 := by
  intro x hx
  have h : repr.symm x ∈ Metric.ball (0:ℂ) 1 := hx.1
  simp only [Metric.mem_ball,dist_zero_right,LinearIsometryEquiv.norm_map] at h ⊢
  exact h

local instance finiteDomainMeasure (d r : ℝ) :
    IsFiniteMeasure (volume.restrict (domain d r : Set (Point 2))) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono (domain_subset d r)).trans_lt measure_ball_lt_top

/-- The actual real transverse coordinate on the donor's bounded domain lies in L². -/
theorem coordinateMemLp (d r : ℝ) :
    MemLp (fun x : Point 2 => x (1:Fin 2)) 2
      (volume.restrict (domain d r : Set (Point 2))) := by
  change MemLp (EuclideanSpace.proj (1:Fin 2) : Point 2 →L[ℝ] ℝ) 2 _
  apply MemLp.of_bound (EuclideanSpace.proj (1:Fin 2)).continuous.aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem (domain d r).isOpen.measurableSet] with x hx
  have hb := domain_subset d r hx
  simp only [Metric.mem_ball,dist_zero_right] at hb
  exact (PiLp.norm_apply_le (p:=2) x (1:Fin 2)).trans hb.le

/-- The actual coordinate directional derivative, including the zero direction. -/
theorem coordinateLineDeriv (x : Point 2) (i : Fin 2) :
    lineDeriv ℝ (fun x : Point 2 => x (1:Fin 2)) x (EuclideanSpace.single i 1) =
      if i=1 then 1 else 0 := by
  have h := (EuclideanSpace.proj (1:Fin 2) : Point 2 →L[ℝ] ℝ).hasFDerivAt (x:=x)
  change lineDeriv ℝ (EuclideanSpace.proj (1:Fin 2) : Point 2 →L[ℝ] ℝ) x
    (EuclideanSpace.single i 1) = _
  rw [h.differentiableAt.lineDeriv_eq_fderiv, h.fderiv]
  simp [EuclideanSpace.proj,PiLp.single_apply,Pi.single_apply,eq_comm]

/-- Reusable real Lipschitz-to-complex Sobolev lift with the *actual* line
derivatives specified as functions, not distributional assumptions. -/
def liftReal {Ω : Opens (Point 2)} {f : Point 2 → ℝ}
    {K : NNReal} (hf : LipschitzWith K f)
    (hmem : MemLp f 2 (volume.restrict (Ω : Set (Point 2))))
    (g : Fin 2 → Point 2 → ℝ)
    (hg : ∀ i x, lineDeriv ℝ f x (EuclideanSpace.single i 1) = g i x)
    (hgm : ∀ i, MemLp (g i) 2 (volume.restrict (Ω : Set (Point 2)))) :
    Sobolev Ω := by
  let u : L2 Ω := hmem.ofReal.toLp (fun x => (f x:ℂ))
  let v : GradientL2 Ω := WithLp.toLp 2 (fun i => (hgm i).ofReal.toLp (fun x => (g i x:ℂ)))
  refine ⟨WithLp.toLp 2 (u,v), ?_⟩
  change IsWeakGradient u v
  intro i φ
  have hL : (∫ x in (Ω : Set (Point 2)),
      fderiv ℝ φ x (EuclideanSpace.single i 1) • u x) =
      ((∫ x in (Ω : Set (Point 2)), f x *
        fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hmem.ofReal.coeFn_toLp] with x hx
    change _ • u x = ↑(f x * _)
    change u x = (f x:ℂ) at hx
    rw [hx]
    simp [Complex.real_smul,mul_comm]
  have hR : (∫ x in (Ω : Set (Point 2)), φ x • v i x) =
      ((∫ x in (Ω : Set (Point 2)), g i x * φ x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [(hgm i).ofReal.coeFn_toLp] with x hx
    change φ x • v i x = ↑(g i x * φ x)
    change v i x = (g i x:ℂ) at hx
    rw [hx]
    simp [Complex.real_smul,mul_comm]
  rw [hL,hR,← Complex.ofReal_neg]
  exact congrArg Complex.ofReal
    (by simpa only [hg] using NeumannProduct.integration_by_parts_lipschitz hf φ i)

/-- Pointwise value of the lift, modulo the L² quotient. -/
theorem liftReal_value {Ω : Opens (Point 2)} {f : Point 2 → ℝ}
    {K : NNReal} (hf : LipschitzWith K f)
    (hmem : MemLp f 2 (volume.restrict (Ω : Set (Point 2))))
    (g : Fin 2 → Point 2 → ℝ)
    (hg : ∀ i x, lineDeriv ℝ f x (EuclideanSpace.single i 1) = g i x)
    (hgm : ∀ i, MemLp (g i) 2 (volume.restrict (Ω : Set (Point 2)))) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Point 2))),
      value Ω (liftReal hf hmem g hg hgm) x = (f x : ℂ) :=
  by
    change ∀ᵐ x ∂(volume.restrict (Ω : Set (Point 2))),
      (hmem.ofReal.toLp (fun x => (f x:ℂ))) x = (f x:ℂ)
    exact hmem.ofReal.coeFn_toLp

/-- Pointwise gradient of the lift, modulo the L² quotient. -/
theorem liftReal_gradient {Ω : Opens (Point 2)} {f : Point 2 → ℝ}
    {K : NNReal} (hf : LipschitzWith K f)
    (hmem : MemLp f 2 (volume.restrict (Ω : Set (Point 2))))
    (g : Fin 2 → Point 2 → ℝ)
    (hg : ∀ i x, lineDeriv ℝ f x (EuclideanSpace.single i 1) = g i x)
    (hgm : ∀ i, MemLp (g i) 2 (volume.restrict (Ω : Set (Point 2)))) (i : Fin 2) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Point 2))),
      gradient Ω (liftReal hf hmem g hg hgm) i x = (g i x : ℂ) :=
  by
    change ∀ᵐ x ∂(volume.restrict (Ω : Set (Point 2))),
      ((hgm i).ofReal.toLp (fun x => (g i x:ℂ))) x = (g i x:ℂ)
    exact (hgm i).ofReal.coeFn_toLp

/-- The actual constant function is in the donor's complex weak Sobolev graph. -/
def constantTrial (d r : ℝ) : Sobolev (domain d r) :=
  liftReal (LipschitzWith.const (1:ℝ)) (memLp_const 1)
    (fun _ _ => 0) (by intro i x; change deriv (fun _ : ℝ => (1:ℝ)) 0 = 0; simp)
    (fun _ => memLp_const 0)

/-- The actual transverse coordinate is in the donor's complex weak Sobolev graph. -/
def transverseTrial (d r : ℝ) : Sobolev (domain d r) :=
  liftReal (EuclideanSpace.proj (1:Fin 2) : Point 2 →L[ℝ] ℝ).lipschitzWith
    (coordinateMemLp d r) (fun i _ => if i=1 then 1 else 0)
    (fun i x => coordinateLineDeriv x i) (fun _ => memLp_const _)

theorem constantValue (d r : ℝ) :
    ∀ᵐ x ∂(volume.restrict (domain d r : Set (Point 2))),
      value (domain d r) (constantTrial d r) x = 1 := by
  simp only [constantTrial]
  exact liftReal_value _ _ _ _ _

theorem transverseValue (d r : ℝ) :
    ∀ᵐ x ∂(volume.restrict (domain d r : Set (Point 2))),
      value (domain d r) (transverseTrial d r) x = (x (1:Fin 2):ℂ) := by
  simp only [transverseTrial]
  exact liftReal_value _ _ _ _ _

theorem constantGradient (d r : ℝ) (i : Fin 2) :
    ∀ᵐ x ∂(volume.restrict (domain d r : Set (Point 2))),
      gradient (domain d r) (constantTrial d r) i x = 0 := by
  simp only [constantTrial]
  exact liftReal_gradient _ _ _ _ _ i

theorem transverseGradient (d r : ℝ) (i : Fin 2) :
    ∀ᵐ x ∂(volume.restrict (domain d r : Set (Point 2))),
      gradient (domain d r) (transverseTrial d r) i x =
        ((if i=1 then 1 else 0 : ℝ):ℂ) := by
  simp only [transverseTrial]
  exact liftReal_gradient _ _ _ _ _ i

/-- Actual physical mass integrals in the donor's Euclidean coordinates. -/
theorem physicalIntegrals (d r : ℝ) (hr : 0 < r) (hfit : |d|+r<1) :
    (∫ _ in (domain d r : Set (Point 2)), (1:ℝ)) = Real.pi*(1-r^2) ∧
    (∫ x in (domain d r : Set (Point 2)), x (1:Fin 2)) = 0 ∧
    (∫ x in (domain d r : Set (Point 2)), (x (1:Fin 2))^2) = Real.pi*(1-r^4)/4 := by
  obtain ⟨h0,h1,h2⟩ := DiskMoments.transverseIntegrals d r hr hfit
  refine ⟨?_,?_,?_⟩
  · rw [transferIntegral]; exact h0
  · rw [transferIntegral]; simpa [Complex.orthonormalBasisOneI_repr_apply] using h1
  · rw [transferIntegral]; simpa [Complex.orthonormalBasisOneI_repr_apply] using h2

end EccentricPolya.SobolevTransverse

#print axioms EccentricPolya.SobolevTransverse.transferIntegral
#print axioms EccentricPolya.SobolevTransverse.coordinateLineDeriv
#print axioms EccentricPolya.SobolevTransverse.liftReal
#print axioms EccentricPolya.SobolevTransverse.liftReal_value
#print axioms EccentricPolya.SobolevTransverse.liftReal_gradient
#print axioms EccentricPolya.SobolevTransverse.constantTrial
#print axioms EccentricPolya.SobolevTransverse.transverseTrial
#print axioms EccentricPolya.SobolevTransverse.physicalIntegrals

import HighDimensionalNeumannPolya.ComplexVariational
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PolyaTransverseTrial
import Mathlib.Tactic

/-!
Actual Euclidean donor domain and measure-preserving transport of the
certified complex-plane integrals. No Sobolev representation assumption.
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

/-- Every point of the transported drum is in the unit ball. -/
theorem domain_subset (d r : ℝ) :
    (domain d r : Set (Point 2)) ⊆ Metric.ball 0 1 := by
  intro x hx
  have h : repr.symm x ∈ Metric.ball (0:ℂ) 1 := hx.1
  simp only [Metric.mem_ball,dist_zero_right,LinearIsometryEquiv.norm_map] at h ⊢
  exact h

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
#print axioms EccentricPolya.SobolevTransverse.domain_subset
#print axioms EccentricPolya.SobolevTransverse.physicalIntegrals

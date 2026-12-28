import PolyaSobolevEigenvalue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Actual smooth and polynomial Sobolev trials

A real C¹ function on the plane need not be globally Lipschitz. Extend
its restriction to the closed unit ball by the real Lipschitz extension
theorem. The extension agrees locally with the original function on the
open drum, so both its values and its weak derivatives there are the
original ones. This uses the actual native complex Sobolev space.
-/
noncomputable section
set_option maxHeartbeats 5000000
open Set Filter MeasureTheory TopologicalSpace Complex
open scoped ENNReal InnerProductSpace Distributions Topology
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)
open HighDimensionalNeumannPolya.ComplexNeumann

local instance finiteDrum (d r : ℝ) :
    IsFiniteMeasure (volume.restrict (domain d r : Set (Point 2))) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono (domain_subset d r)).trans_lt measure_ball_lt_top

theorem continuousMemLp (d r : ℝ) {f : Point 2 → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (domain d r : Set (Point 2))) := by
  have hne : (Metric.closedBall (0 : Point 2) 1).Nonempty :=
    ⟨0,Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall (0 : Point 2) 1).exists_isMaxOn
    hne hf.norm.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable ‖f x‖
  filter_upwards [ae_restrict_mem (domain d r).isOpen.measurableSet] with y hy
  exact hmax (Metric.ball_subset_closedBall (domain_subset d r hy))

/-- Actual C¹ trial in the native complex weak graph, keeping its real
value and directional derivative representations on the drum. -/
theorem smoothLiftExists (d r : ℝ) (f : Point 2 → ℝ) (hf : ContDiff ℝ 1 f) :
    ∃ u : Sobolev (domain d r),
      (∀ᵐ x ∂(volume.restrict (domain d r : Set (Point 2))),
        value (domain d r) u x = (f x : ℂ)) ∧
      ∀ i, ∀ᵐ x ∂(volume.restrict (domain d r : Set (Point 2))),
        gradient (domain d r) u i x =
          ((fderiv ℝ f x (EuclideanSpace.single i 1) : ℝ) : ℂ) := by
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith
    (by decide) (convex_closedBall (0:Point 2) 1)
    (isCompact_closedBall (0:Point 2) 1)
  obtain ⟨g,hg,heq⟩ := hK.extend_real
  have hlocal {x : Point 2} (hx : x ∈ (domain d r : Set (Point 2))) :
      f =ᶠ[𝓝 x] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (domain_subset d r hx)] with y hy
    exact heq (Metric.ball_subset_closedBall hy)
  have hae : f =ᵐ[volume.restrict (domain d r : Set (Point 2))] g := by
    filter_upwards [ae_restrict_mem (domain d r).isOpen.measurableSet] with x hx
    exact (hlocal hx).eq_of_nhds
  have hde (i : Fin 2) :
      (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) =ᵐ[
        volume.restrict (domain d r : Set (Point 2))]
        (fun x => lineDeriv ℝ g x (EuclideanSpace.single i 1)) := by
    filter_upwards [ae_restrict_mem (domain d r).isOpen.measurableSet] with x hx
    have hd := (hf.differentiable (by decide) x).hasFDerivAt.congr_of_eventuallyEq (hlocal hx).symm
    rw [hd.differentiableAt.lineDeriv_eq_fderiv,hd.fderiv]
  have hmem : MemLp g 2 (volume.restrict (domain d r : Set (Point 2))) :=
    (memLp_congr_ae hae).mp (continuousMemLp d r hf.continuous)
  let l : Fin 2 → Point 2 → ℝ := fun i x => lineDeriv ℝ g x (EuclideanSpace.single i 1)
  have hlm (i : Fin 2) : MemLp (l i) 2 (volume.restrict (domain d r : Set (Point 2))) :=
    (memLp_congr_ae (hde i)).mp
      (continuousMemLp d r ((hf.continuous_fderiv (by decide)).clm_apply continuous_const))
  let u := liftReal hg hmem l (fun _ _ => rfl) hlm
  refine ⟨u,?_,?_⟩
  · have hv := liftReal_value hg hmem l (fun _ _ => rfl) hlm
    filter_upwards [hv,hae] with x hx he
    exact hx.trans (congrArg Complex.ofReal he.symm)
  · intro i
    have hv := liftReal_gradient hg hmem l (fun _ _ => rfl) hlm i
    filter_upwards [hv,hde i] with x hx he
    exact hx.trans (congrArg Complex.ofReal he.symm)

abbrev PlanePoly := MvPolynomial (Fin 2) ℝ

/-- Polynomial evaluation in the actual two Euclidean coordinates. -/
def polynomial (p : PlanePoly) (x : Point 2) : ℝ :=
  MvPolynomial.eval (fun i => x i) p

theorem polynomialSmooth (p : PlanePoly) : ContDiff ℝ 1 (polynomial p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [show polynomial (MvPolynomial.C a) = (fun _ : Point 2 => a) by funext x; simp [polynomial]]
      exact contDiff_const
  | add p q hp hq =>
      rw [show polynomial (p+q) = (fun x => polynomial p x+polynomial q x) by funext x; simp [polynomial]]
      exact hp.add hq
  | mul_X p i hp =>
      have hi : ContDiff ℝ 1 (fun x : Point 2 => x i) :=
        (EuclideanSpace.proj i : Point 2 →L[ℝ] ℝ).contDiff
      rw [show polynomial (p*MvPolynomial.X i) = (fun x => polynomial p x*x i) by funext x; simp [polynomial]]
      exact hp.mul hi

/-- The symbolic partial derivative is the actual Euclidean directional derivative. -/
theorem polynomialDerivative (p : PlanePoly) (x : Point 2) (i : Fin 2) :
    fderiv ℝ (polynomial p) x (EuclideanSpace.single i 1) =
      polynomial (MvPolynomial.pderiv i p) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [show polynomial (MvPolynomial.C a) = (fun _ : Point 2 => a) by funext x; simp [polynomial]]
      simp [polynomial]
  | add p q hp hq =>
      have he : polynomial (p+q) = polynomial p + polynomial q := by funext x; simp [polynomial]
      rw [he,fderiv_add ((polynomialSmooth p).differentiable (by decide) x)
        ((polynomialSmooth q).differentiable (by decide) x),add_apply,hp,hq]
      simp [polynomial]
  | mul_X p j hp =>
      have he : polynomial (p*MvPolynomial.X j) = fun x => polynomial p x*x j := by
        funext x
        simp [polynomial]
      have hj := (EuclideanSpace.proj j : Point 2 →L[ℝ] ℝ).hasFDerivAt (x:=x)
      have h := ((polynomialSmooth p).differentiable (by decide) x).hasFDerivAt.mul hj
      have hh := congrArg (fun A : Point 2 →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) h.fderiv
      change fderiv ℝ (fun y : Point 2 => polynomial p y*y j) x
        (EuclideanSpace.single i 1) = _ at hh
      rw [he,hh]
      by_cases hij : i=j
      · subst j
        simp [polynomial,MvPolynomial.pderiv_X,EuclideanSpace.proj,PiLp.single_apply,
          hp,add_comm,mul_comm]
      · simp [polynomial,MvPolynomial.pderiv_X,EuclideanSpace.proj,PiLp.single_apply,
          hp,hij,Ne.symm hij,mul_comm]

/-- Actual polynomial Sobolev element, retaining symbolic partials exactly a.e. -/
theorem polynomialLiftExists (d r : ℝ) (p : PlanePoly) :
    ∃ u : Sobolev (domain d r),
      (∀ᵐ x ∂(volume.restrict (domain d r : Set (Point 2))),
        value (domain d r) u x = (polynomial p x : ℂ)) ∧
      ∀ i, ∀ᵐ x ∂(volume.restrict (domain d r : Set (Point 2))),
        gradient (domain d r) u i x = (polynomial (MvPolynomial.pderiv i p) x : ℂ) := by
  obtain ⟨u,hu,hg⟩ := smoothLiftExists d r (polynomial p) (polynomialSmooth p)
  refine ⟨u,hu,?_⟩
  intro i
  filter_upwards [hg i] with x hx
  rwa [polynomialDerivative] at hx

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.continuousMemLp
#print axioms EccentricPolya.SobolevTransverse.smoothLiftExists
#print axioms EccentricPolya.SobolevTransverse.polynomialSmooth
#print axioms EccentricPolya.SobolevTransverse.polynomialDerivative
#print axioms EccentricPolya.SobolevTransverse.polynomialLiftExists

#print axioms ContDiffOn.exists_lipschitzOnWith
#print axioms LipschitzOnWith.extend_real
#print axioms ContDiff.differentiable
#print axioms ContDiff.continuous_fderiv
#print axioms Filter.EventuallyEq.eq_of_nhds
#print axioms MeasureTheory.memLp_congr_ae
#print axioms Continuous.clm_apply

import PolyaDiskMoments
import EccentricPolyaBridge
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Realization of nested mass and energy by actual polynomial integration

The carrier is a real polynomial in the two genuine plane coordinates, with
a coordinate partial derivative proved by differentiation along a coordinate
line. The mass and energy are actual integrals at the archive scale, and both
instances of the existing analytic Nested interface follow from disk
containment and nonnegative squares.
-/

noncomputable section
open Set MeasureTheory
namespace EccentricPolya.DiskForms
open Analytic Trial

abbrev Poly := MvPolynomial (Fin 2) ℝ

/-- The two standard coordinate functions of the complex plane. -/
def coords (z : ℂ) (i : Fin 2) : ℝ := if i = 0 then z.re else z.im

/-- Evaluation in genuine real plane coordinates. -/
def ev (z : ℂ) : Poly →ₐ[ℝ] ℝ := MvPolynomial.aeval (coords z)

theorem evContinuous (p : Poly) : Continuous (fun z : ℂ => ev z p) := by
  have h : Continuous coords := by
    apply continuous_pi
    intro i
    by_cases hi : i=0
    · simpa [coords,hi] using Complex.continuous_re
    · simpa [coords,hi] using Complex.continuous_im
  simpa [ev, MvPolynomial.aeval_eq_eval,Function.comp_def] using p.continuous_eval.comp h

/-- The symbolic partial derivative equals the actual derivative along the
corresponding real coordinate line. -/
theorem coordinateDerivative (p : Poly) (x : Fin 2 → ℝ) (k : Fin 2) :
    HasDerivAt (fun t : ℝ => MvPolynomial.eval
      (fun i => x i + if i = k then t else 0) p)
      (MvPolynomial.eval x (MvPolynomial.pderiv k p)) 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
      simpa using (hasDerivAt_const (0:ℝ) a)
  | add p q hp hq =>
      simp only [map_add]
      rw [show (fun t : ℝ => MvPolynomial.eval (fun i => x i + if i=k then t else 0) p +
        MvPolynomial.eval (fun i => x i + if i=k then t else 0) q) =
        (fun t : ℝ => MvPolynomial.eval (fun i => x i + if i=k then t else 0) p) +
        (fun t : ℝ => MvPolynomial.eval (fun i => x i + if i=k then t else 0) q) by rfl]
      exact hp.add hq
  | mul_X p n hp =>
      have hline : HasDerivAt (fun t : ℝ => x n + if n=k then t else 0)
          (if n=k then 1 else 0) 0 := by
        by_cases h : n=k
        · simpa [h] using (hasDerivAt_id (0:ℝ)).const_add (x n)
        · simpa [h] using hasDerivAt_const (0:ℝ) (x n)
      have hv : (fun i : Fin 2 => x i + if i=k then (0:ℝ) else 0) = x := by
        funext i
        split <;> simp
      rw [show (fun t : ℝ => MvPolynomial.eval (fun i => x i + if i=k then t else 0)
        (p * MvPolynomial.X n)) =
        (fun t : ℝ => MvPolynomial.eval (fun i => x i + if i=k then t else 0) p) *
        (fun t : ℝ => x n + if n=k then t else 0) by funext t; simp]
      apply (hp.mul hline).congr_deriv
      by_cases h : n=k <;> simp [MvPolynomial.pderiv_X,h,eq_comm,add_comm,mul_comm]

private theorem integrableEval (p : Poly) (c R : ℝ) :
    IntegrableOn (fun z : ℂ => ev z p) (Metric.ball (c:ℂ) R) :=
  ((evContinuous p).continuousOn.integrableOn_compact
    (isCompact_closedBall (c:ℂ) R)).mono_set Metric.ball_subset_closedBall

/-- The positive prescribed normalizing scale (area divided by pi). -/
def scale : ℝ := (Trial.unit:ℝ)*(Trial.q:ℝ)^2/Real.pi

private theorem scale_nonneg : 0 ≤ scale := by
  unfold scale
  positivity

/-- Disk integration of real polynomials, at the verifier's exact scale. -/
def integralEval (c R : ℝ) : Poly →ₗ[ℝ] ℝ where
  toFun p := scale * ∫ z in Metric.ball ((c/(Trial.q:ℝ):ℝ):ℂ) (R/Trial.q), ev z p
  map_add' p u := by
    simp only [map_add]
    rw [integral_add (integrableEval p _ _) (integrableEval u _ _)]
    ring
  map_smul' a p := by
    simp only [map_smul,smul_eq_mul,integral_const_mul,RingHom.id_apply]
    ring

/-- Mass = integral of actual products of real polynomials. -/
def mass : Disks Poly := fun c R =>
  { toFun := fun p => (integralEval c R).comp (LinearMap.mul ℝ Poly p)
    map_add' := by intro p q; ext u; simp [LinearMap.comp_apply]
    map_smul' := by intro a p; ext u; simp [LinearMap.comp_apply] }

theorem massApply (c R : ℝ) (p q : Poly) :
    mass c R p q = scale *
      ∫ z in Metric.ball ((c/(Trial.q:ℝ):ℝ):ℂ) (R/Trial.q), ev z p * ev z q := by
  change scale * (∫ z in Metric.ball ((c/(Trial.q:ℝ):ℝ):ℂ) (R/Trial.q),
    ev z (p*q)) = _
  simp

private theorem diskSubset {c a d b : ℝ} (h : |c-d|+a ≤ b) :
    Metric.ball ((c/(Trial.q:ℝ):ℝ):ℂ) (a/Trial.q) ⊆
      Metric.ball ((d/(Trial.q:ℝ):ℝ):ℂ) (b/Trial.q) := by
  have hq : 0 < (Trial.q:ℝ) := by norm_num [Trial.q]
  intro z hz
  change dist z ((c/(Trial.q:ℝ):ℝ):ℂ) < a/Trial.q at hz
  change dist z ((d/(Trial.q:ℝ):ℝ):ℂ) < b/Trial.q
  have hc : dist ((c/(Trial.q:ℝ):ℝ):ℂ) ((d/(Trial.q:ℝ):ℝ):ℂ) = |c-d|/Trial.q := by
    rw [dist_eq_norm,← Complex.ofReal_sub,← sub_div,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hq]
  have hd : a/(Trial.q:ℝ)+|c-d|/Trial.q ≤ b/Trial.q := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hq.le
  linarith [dist_triangle z ((c/(Trial.q:ℝ):ℝ):ℂ) ((d/(Trial.q:ℝ):ℝ):ℂ)]

/-- Discharges the actual mass-monotonicity premise of #217. -/
theorem massNested : Nested mass := by
  intro c a d b _ h p
  rw [massApply,massApply]
  apply mul_le_mul_of_nonneg_left _ scale_nonneg
  have hi : IntegrableOn (fun z : ℂ => ev z p * ev z p)
      (Metric.ball ((d/(Trial.q:ℝ):ℝ):ℂ) (b/Trial.q)) := by
    simpa only [map_mul] using integrableEval (p*p) (d/Trial.q) (b/Trial.q)
  apply setIntegral_mono_set hi
    (Filter.Eventually.of_forall (fun z => mul_self_nonneg (ev z p)))
  exact Filter.Eventually.of_forall (diskSubset h)

private def pullback (B : Form Poly) (L : Poly →ₗ[ℝ] Poly) : Form Poly where
  toFun p := (B (L p)).comp L
  map_add' p q := by ext u; simp
  map_smul' a p := by ext u; simp

/-- Gradient energy = sum of the two coordinate derivative products. -/
def energy : Disks Poly := fun c R =>
  pullback (mass c R) (MvPolynomial.pderiv 0).toLinearMap +
    pullback (mass c R) (MvPolynomial.pderiv 1).toLinearMap

/-- Actual continuous energy pairing of the partial derivatives. -/
theorem energyApply (c R : ℝ) (p q : Poly) :
    energy c R p q = scale *
      ∫ z in Metric.ball ((c/(Trial.q:ℝ):ℝ):ℂ) (R/Trial.q),
        ev z (MvPolynomial.pderiv 0 p)*ev z (MvPolynomial.pderiv 0 q) +
        ev z (MvPolynomial.pderiv 1 p)*ev z (MvPolynomial.pderiv 1 q) := by
  change mass c R (MvPolynomial.pderiv 0 p) (MvPolynomial.pderiv 0 q) +
      mass c R (MvPolynomial.pderiv 1 p) (MvPolynomial.pderiv 1 q) = _
  rw [massApply,massApply,← mul_add]
  congr 1
  symm
  apply integral_add
  · simpa only [IntegrableOn,map_mul] using
      integrableEval (MvPolynomial.pderiv 0 p * MvPolynomial.pderiv 0 q) (c/Trial.q) (R/Trial.q)
  · simpa only [IntegrableOn,map_mul] using
      integrableEval (MvPolynomial.pderiv 1 p * MvPolynomial.pderiv 1 q) (c/Trial.q) (R/Trial.q)

/-- Discharges the actual energy-monotonicity premise of #217. -/
theorem energyNested : Nested energy := by
  intro c a d b ha h p
  change mass c a (MvPolynomial.pderiv 0 p) (MvPolynomial.pderiv 0 p) +
      mass c a (MvPolynomial.pderiv 1 p) (MvPolynomial.pderiv 1 p) ≤
    mass d b (MvPolynomial.pderiv 0 p) (MvPolynomial.pderiv 0 p) +
      mass d b (MvPolynomial.pderiv 1 p) (MvPolynomial.pderiv 1 p)
  exact add_le_add (massNested c a d b ha h _) (massNested c a d b ha h _)

/-- The real integration forms are concrete witnesses of both nested
assumptions in the original analytic reduction. -/
theorem actualNested : Nested mass ∧ Nested energy := ⟨massNested,energyNested⟩

end EccentricPolya.DiskForms

#print axioms EccentricPolya.DiskForms.coordinateDerivative
#print axioms EccentricPolya.DiskForms.massApply
#print axioms EccentricPolya.DiskForms.massNested
#print axioms EccentricPolya.DiskForms.energyNested
#print axioms EccentricPolya.DiskForms.actualNested

#print axioms EccentricPolya.DiskForms.energyApply

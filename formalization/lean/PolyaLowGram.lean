import PolyaLowMoments
import EccentricPolya

/-!
# Native real Gram tables for the five early #217 trial modes

The fixed basis is 1,X,Y,XY,X²−Y², as in EccentricPolya.lean. Every
entry is checked by a polynomial identity and the actual integral table.
-/
noncomputable section
set_option maxHeartbeats 10000000
open Set Filter MeasureTheory Complex
open scoped ENNReal
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)
open HighDimensionalNeumannPolya
open HighDimensionalNeumannPolya.ComplexNeumann

private theorem polynomialIntegrable (d r : ℝ) (p : PlanePoly) :
    IntegrableOn (polynomial p) (domain d r : Set (Point 2)) := by
  have hc := (polynomialSmooth p).continuous
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0:Point 2) 1)).mono_set
    ((domain_subset d r).trans Metric.ball_subset_closedBall)

private def drumEval (d r : ℝ) : PlanePoly →ₗ[ℝ] ℝ where
  toFun p := ∫ x in (domain d r : Set (Point 2)), polynomial p x
  map_add' p q := by
    change (∫ x in (domain d r : Set (Point 2)), polynomial (p+q) x) = _
    have he : polynomial (p+q) = fun x => polynomial p x+polynomial q x := by
      funext x; simp [polynomial]
    rw [he,integral_add (polynomialIntegrable d r p) (polynomialIntegrable d r q)] <;> rfl
  map_smul' s p := by
    change (∫ x in (domain d r : Set (Point 2)), polynomial (s • p) x) = _
    have he : polynomial (s • p) = fun x => s*polynomial p x := by
      funext x; simp [polynomial,MvPolynomial.smul_eq_C_mul]
    rw [he,integral_const_mul] <;> rfl

private def mono (i j : ℕ) : PlanePoly := (MvPolynomial.X 0)^i*(MvPolynomial.X 1)^j

private theorem drumEvalMono (d r : ℝ) (hr : 0≤r) (hfit : |d|+r<1) (i j : ℕ) (hij : i+j≤4) :
    drumEval d r (mono i j) = lowDrumMoment d r i j := by
  change (∫ x in (domain d r : Set (Point 2)), polynomial (mono i j) x) = _
  simp only [polynomial,mono,map_mul,map_pow,MvPolynomial.eval_X]
  exact lowDrumMomentExact d r hr hfit i j hij

def lowBasis : Fin 5 → PlanePoly :=
  ![1,MvPolynomial.X 0,MvPolynomial.X 1,(MvPolynomial.X 0)*(MvPolynomial.X 1),
    (MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2]

def lowM (d r : ℝ) : Fin 5 → Fin 5 → ℝ :=
  ![![lowDrumMoment d r 0 0, lowDrumMoment d r 1 0, lowDrumMoment d r 0 1, lowDrumMoment d r 1 1, lowDrumMoment d r 2 0 - lowDrumMoment d r 0 2],
    ![lowDrumMoment d r 1 0, lowDrumMoment d r 2 0, lowDrumMoment d r 1 1, lowDrumMoment d r 2 1, lowDrumMoment d r 3 0 - lowDrumMoment d r 1 2],
    ![lowDrumMoment d r 0 1, lowDrumMoment d r 1 1, lowDrumMoment d r 0 2, lowDrumMoment d r 1 2, lowDrumMoment d r 2 1 - lowDrumMoment d r 0 3],
    ![lowDrumMoment d r 1 1, lowDrumMoment d r 2 1, lowDrumMoment d r 1 2, lowDrumMoment d r 2 2, lowDrumMoment d r 3 1 - lowDrumMoment d r 1 3],
    ![lowDrumMoment d r 2 0 - lowDrumMoment d r 0 2, lowDrumMoment d r 3 0 - lowDrumMoment d r 1 2, lowDrumMoment d r 2 1 - lowDrumMoment d r 0 3, lowDrumMoment d r 3 1 - lowDrumMoment d r 1 3, lowDrumMoment d r 4 0 - 2*(lowDrumMoment d r 2 2) + lowDrumMoment d r 0 4]]

def lowK (d r : ℝ) : Fin 5 → Fin 5 → ℝ :=
  ![![0, 0, 0, 0, 0],
    ![0, lowDrumMoment d r 0 0, 0, lowDrumMoment d r 0 1, 2*(lowDrumMoment d r 1 0)],
    ![0, 0, lowDrumMoment d r 0 0, lowDrumMoment d r 1 0, -2*(lowDrumMoment d r 0 1)],
    ![0, lowDrumMoment d r 0 1, lowDrumMoment d r 1 0, lowDrumMoment d r 0 2 + lowDrumMoment d r 2 0, 0],
    ![0, 2*(lowDrumMoment d r 1 0), -2*(lowDrumMoment d r 0 1), 0, 4*(lowDrumMoment d r 2 0) + 4*(lowDrumMoment d r 0 2)]]

/-- Exact actual full five-mode mass matrix. -/
theorem lowMassExact (d r : ℝ) (hr : 0≤r) (hfit : |d|+r<1) (i j : Fin 5) :
    (∫ x in (domain d r : Set (Point 2)), polynomial (lowBasis i) x * polynomial (lowBasis j) x) =
      lowM d r i j := by
  have hmul : (fun x => polynomial (lowBasis i) x*polynomial (lowBasis j) x) =
      polynomial (lowBasis i*lowBasis j) := by
    funext x; simp [polynomial]
  rw [hmul]
  change drumEval d r (lowBasis i*lowBasis j) = _
  fin_cases i <;> fin_cases j
  · change drumEval d r ((1 : PlanePoly) * (1 : PlanePoly)) = lowDrumMoment d r 0 0
    rw [show (1 : PlanePoly) * (1 : PlanePoly) = mono 0 0 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r ((1 : PlanePoly) * (MvPolynomial.X 0 : PlanePoly)) = lowDrumMoment d r 1 0
    rw [show (1 : PlanePoly) * (MvPolynomial.X 0 : PlanePoly) = mono 1 0 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r ((1 : PlanePoly) * (MvPolynomial.X 1 : PlanePoly)) = lowDrumMoment d r 0 1
    rw [show (1 : PlanePoly) * (MvPolynomial.X 1 : PlanePoly) = mono 0 1 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r ((1 : PlanePoly) * ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)) = lowDrumMoment d r 1 1
    rw [show (1 : PlanePoly) * ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly) = mono 1 1 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r ((1 : PlanePoly) * ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)) = lowDrumMoment d r 2 0 - lowDrumMoment d r 0 2
    rw [show (1 : PlanePoly) * ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly) = mono 2 0 - mono 0 2 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r ((MvPolynomial.X 0 : PlanePoly) * (1 : PlanePoly)) = lowDrumMoment d r 1 0
    rw [show (MvPolynomial.X 0 : PlanePoly) * (1 : PlanePoly) = mono 1 0 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r ((MvPolynomial.X 0 : PlanePoly) * (MvPolynomial.X 0 : PlanePoly)) = lowDrumMoment d r 2 0
    rw [show (MvPolynomial.X 0 : PlanePoly) * (MvPolynomial.X 0 : PlanePoly) = mono 2 0 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r ((MvPolynomial.X 0 : PlanePoly) * (MvPolynomial.X 1 : PlanePoly)) = lowDrumMoment d r 1 1
    rw [show (MvPolynomial.X 0 : PlanePoly) * (MvPolynomial.X 1 : PlanePoly) = mono 1 1 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r ((MvPolynomial.X 0 : PlanePoly) * ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)) = lowDrumMoment d r 2 1
    rw [show (MvPolynomial.X 0 : PlanePoly) * ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly) = mono 2 1 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r ((MvPolynomial.X 0 : PlanePoly) * ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)) = lowDrumMoment d r 3 0 - lowDrumMoment d r 1 2
    rw [show (MvPolynomial.X 0 : PlanePoly) * ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly) = mono 3 0 - mono 1 2 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r ((MvPolynomial.X 1 : PlanePoly) * (1 : PlanePoly)) = lowDrumMoment d r 0 1
    rw [show (MvPolynomial.X 1 : PlanePoly) * (1 : PlanePoly) = mono 0 1 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r ((MvPolynomial.X 1 : PlanePoly) * (MvPolynomial.X 0 : PlanePoly)) = lowDrumMoment d r 1 1
    rw [show (MvPolynomial.X 1 : PlanePoly) * (MvPolynomial.X 0 : PlanePoly) = mono 1 1 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r ((MvPolynomial.X 1 : PlanePoly) * (MvPolynomial.X 1 : PlanePoly)) = lowDrumMoment d r 0 2
    rw [show (MvPolynomial.X 1 : PlanePoly) * (MvPolynomial.X 1 : PlanePoly) = mono 0 2 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r ((MvPolynomial.X 1 : PlanePoly) * ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)) = lowDrumMoment d r 1 2
    rw [show (MvPolynomial.X 1 : PlanePoly) * ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly) = mono 1 2 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r ((MvPolynomial.X 1 : PlanePoly) * ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)) = lowDrumMoment d r 2 1 - lowDrumMoment d r 0 3
    rw [show (MvPolynomial.X 1 : PlanePoly) * ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly) = mono 2 1 - mono 0 3 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r (((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly) * (1 : PlanePoly)) = lowDrumMoment d r 1 1
    rw [show ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly) * (1 : PlanePoly) = mono 1 1 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r (((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly) * (MvPolynomial.X 0 : PlanePoly)) = lowDrumMoment d r 2 1
    rw [show ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly) * (MvPolynomial.X 0 : PlanePoly) = mono 2 1 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r (((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly) * (MvPolynomial.X 1 : PlanePoly)) = lowDrumMoment d r 1 2
    rw [show ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly) * (MvPolynomial.X 1 : PlanePoly) = mono 1 2 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r (((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly) * ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)) = lowDrumMoment d r 2 2
    rw [show ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly) * ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly) = mono 2 2 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r (((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly) * ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)) = lowDrumMoment d r 3 1 - lowDrumMoment d r 1 3
    rw [show ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly) * ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly) = mono 3 1 - mono 1 3 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r (((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly) * (1 : PlanePoly)) = lowDrumMoment d r 2 0 - lowDrumMoment d r 0 2
    rw [show ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly) * (1 : PlanePoly) = mono 2 0 - mono 0 2 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r (((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly) * (MvPolynomial.X 0 : PlanePoly)) = lowDrumMoment d r 3 0 - lowDrumMoment d r 1 2
    rw [show ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly) * (MvPolynomial.X 0 : PlanePoly) = mono 3 0 - mono 1 2 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r (((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly) * (MvPolynomial.X 1 : PlanePoly)) = lowDrumMoment d r 2 1 - lowDrumMoment d r 0 3
    rw [show ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly) * (MvPolynomial.X 1 : PlanePoly) = mono 2 1 - mono 0 3 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r (((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly) * ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)) = lowDrumMoment d r 3 1 - lowDrumMoment d r 1 3
    rw [show ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly) * ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly) = mono 3 1 - mono 1 3 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change drumEval d r (((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly) * ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)) = lowDrumMoment d r 4 0 - 2*(lowDrumMoment d r 2 2) + lowDrumMoment d r 0 4
    rw [show ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly) * ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly) = mono 4 0 - (2:ℝ) • (mono 2 2) + mono 0 4 by simp [mono] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]

/-- Exact actual full five-mode Dirichlet energy matrix. -/
theorem lowEnergyExact (d r : ℝ) (hr : 0≤r) (hfit : |d|+r<1) (i j : Fin 5) :
    (∑ l : Fin 2, ∫ x in (domain d r : Set (Point 2)),
      polynomial (MvPolynomial.pderiv l (lowBasis i)) x *
      polynomial (MvPolynomial.pderiv l (lowBasis j)) x) = lowK d r i j := by
  have hmul (l : Fin 2) :
      (fun x => polynomial (MvPolynomial.pderiv l (lowBasis i)) x *
        polynomial (MvPolynomial.pderiv l (lowBasis j)) x) =
      polynomial ((MvPolynomial.pderiv l (lowBasis i))*(MvPolynomial.pderiv l (lowBasis j))) := by
    funext x; simp [polynomial]
  simp_rw [hmul]
  change (∑ l : Fin 2, drumEval d r
    ((MvPolynomial.pderiv l (lowBasis i))*(MvPolynomial.pderiv l (lowBasis j)))) = _
  fin_cases i <;> fin_cases j
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l (1 : PlanePoly)) *
        (MvPolynomial.pderiv l (1 : PlanePoly)))) = 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 (1 : PlanePoly))*(MvPolynomial.pderiv 0 (1 : PlanePoly))+
      (MvPolynomial.pderiv 1 (1 : PlanePoly))*(MvPolynomial.pderiv 1 (1 : PlanePoly)) =
      0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l (1 : PlanePoly)) *
        (MvPolynomial.pderiv l (MvPolynomial.X 0 : PlanePoly)))) = 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 (1 : PlanePoly))*(MvPolynomial.pderiv 0 (MvPolynomial.X 0 : PlanePoly))+
      (MvPolynomial.pderiv 1 (1 : PlanePoly))*(MvPolynomial.pderiv 1 (MvPolynomial.X 0 : PlanePoly)) =
      0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l (1 : PlanePoly)) *
        (MvPolynomial.pderiv l (MvPolynomial.X 1 : PlanePoly)))) = 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 (1 : PlanePoly))*(MvPolynomial.pderiv 0 (MvPolynomial.X 1 : PlanePoly))+
      (MvPolynomial.pderiv 1 (1 : PlanePoly))*(MvPolynomial.pderiv 1 (MvPolynomial.X 1 : PlanePoly)) =
      0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l (1 : PlanePoly)) *
        (MvPolynomial.pderiv l ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)))) = 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 (1 : PlanePoly))*(MvPolynomial.pderiv 0 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly))+
      (MvPolynomial.pderiv 1 (1 : PlanePoly))*(MvPolynomial.pderiv 1 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)) =
      0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l (1 : PlanePoly)) *
        (MvPolynomial.pderiv l ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)))) = 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 (1 : PlanePoly))*(MvPolynomial.pderiv 0 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly))+
      (MvPolynomial.pderiv 1 (1 : PlanePoly))*(MvPolynomial.pderiv 1 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)) =
      0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l (MvPolynomial.X 0 : PlanePoly)) *
        (MvPolynomial.pderiv l (1 : PlanePoly)))) = 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 (MvPolynomial.X 0 : PlanePoly))*(MvPolynomial.pderiv 0 (1 : PlanePoly))+
      (MvPolynomial.pderiv 1 (MvPolynomial.X 0 : PlanePoly))*(MvPolynomial.pderiv 1 (1 : PlanePoly)) =
      0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l (MvPolynomial.X 0 : PlanePoly)) *
        (MvPolynomial.pderiv l (MvPolynomial.X 0 : PlanePoly)))) = lowDrumMoment d r 0 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 (MvPolynomial.X 0 : PlanePoly))*(MvPolynomial.pderiv 0 (MvPolynomial.X 0 : PlanePoly))+
      (MvPolynomial.pderiv 1 (MvPolynomial.X 0 : PlanePoly))*(MvPolynomial.pderiv 1 (MvPolynomial.X 0 : PlanePoly)) =
      mono 0 0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l (MvPolynomial.X 0 : PlanePoly)) *
        (MvPolynomial.pderiv l (MvPolynomial.X 1 : PlanePoly)))) = 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 (MvPolynomial.X 0 : PlanePoly))*(MvPolynomial.pderiv 0 (MvPolynomial.X 1 : PlanePoly))+
      (MvPolynomial.pderiv 1 (MvPolynomial.X 0 : PlanePoly))*(MvPolynomial.pderiv 1 (MvPolynomial.X 1 : PlanePoly)) =
      0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l (MvPolynomial.X 0 : PlanePoly)) *
        (MvPolynomial.pderiv l ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)))) = lowDrumMoment d r 0 1
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 (MvPolynomial.X 0 : PlanePoly))*(MvPolynomial.pderiv 0 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly))+
      (MvPolynomial.pderiv 1 (MvPolynomial.X 0 : PlanePoly))*(MvPolynomial.pderiv 1 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)) =
      mono 0 1 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l (MvPolynomial.X 0 : PlanePoly)) *
        (MvPolynomial.pderiv l ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)))) = 2*(lowDrumMoment d r 1 0)
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 (MvPolynomial.X 0 : PlanePoly))*(MvPolynomial.pderiv 0 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly))+
      (MvPolynomial.pderiv 1 (MvPolynomial.X 0 : PlanePoly))*(MvPolynomial.pderiv 1 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)) =
      (2:ℝ) • (mono 1 0) by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l (MvPolynomial.X 1 : PlanePoly)) *
        (MvPolynomial.pderiv l (1 : PlanePoly)))) = 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 (MvPolynomial.X 1 : PlanePoly))*(MvPolynomial.pderiv 0 (1 : PlanePoly))+
      (MvPolynomial.pderiv 1 (MvPolynomial.X 1 : PlanePoly))*(MvPolynomial.pderiv 1 (1 : PlanePoly)) =
      0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l (MvPolynomial.X 1 : PlanePoly)) *
        (MvPolynomial.pderiv l (MvPolynomial.X 0 : PlanePoly)))) = 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 (MvPolynomial.X 1 : PlanePoly))*(MvPolynomial.pderiv 0 (MvPolynomial.X 0 : PlanePoly))+
      (MvPolynomial.pderiv 1 (MvPolynomial.X 1 : PlanePoly))*(MvPolynomial.pderiv 1 (MvPolynomial.X 0 : PlanePoly)) =
      0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l (MvPolynomial.X 1 : PlanePoly)) *
        (MvPolynomial.pderiv l (MvPolynomial.X 1 : PlanePoly)))) = lowDrumMoment d r 0 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 (MvPolynomial.X 1 : PlanePoly))*(MvPolynomial.pderiv 0 (MvPolynomial.X 1 : PlanePoly))+
      (MvPolynomial.pderiv 1 (MvPolynomial.X 1 : PlanePoly))*(MvPolynomial.pderiv 1 (MvPolynomial.X 1 : PlanePoly)) =
      mono 0 0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l (MvPolynomial.X 1 : PlanePoly)) *
        (MvPolynomial.pderiv l ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)))) = lowDrumMoment d r 1 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 (MvPolynomial.X 1 : PlanePoly))*(MvPolynomial.pderiv 0 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly))+
      (MvPolynomial.pderiv 1 (MvPolynomial.X 1 : PlanePoly))*(MvPolynomial.pderiv 1 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)) =
      mono 1 0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l (MvPolynomial.X 1 : PlanePoly)) *
        (MvPolynomial.pderiv l ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)))) = -2*(lowDrumMoment d r 0 1)
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 (MvPolynomial.X 1 : PlanePoly))*(MvPolynomial.pderiv 0 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly))+
      (MvPolynomial.pderiv 1 (MvPolynomial.X 1 : PlanePoly))*(MvPolynomial.pderiv 1 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)) =
      -(2:ℝ) • (mono 0 1) by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)) *
        (MvPolynomial.pderiv l (1 : PlanePoly)))) = 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly))*(MvPolynomial.pderiv 0 (1 : PlanePoly))+
      (MvPolynomial.pderiv 1 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly))*(MvPolynomial.pderiv 1 (1 : PlanePoly)) =
      0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)) *
        (MvPolynomial.pderiv l (MvPolynomial.X 0 : PlanePoly)))) = lowDrumMoment d r 0 1
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly))*(MvPolynomial.pderiv 0 (MvPolynomial.X 0 : PlanePoly))+
      (MvPolynomial.pderiv 1 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly))*(MvPolynomial.pderiv 1 (MvPolynomial.X 0 : PlanePoly)) =
      mono 0 1 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)) *
        (MvPolynomial.pderiv l (MvPolynomial.X 1 : PlanePoly)))) = lowDrumMoment d r 1 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly))*(MvPolynomial.pderiv 0 (MvPolynomial.X 1 : PlanePoly))+
      (MvPolynomial.pderiv 1 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly))*(MvPolynomial.pderiv 1 (MvPolynomial.X 1 : PlanePoly)) =
      mono 1 0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)) *
        (MvPolynomial.pderiv l ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)))) = lowDrumMoment d r 0 2 + lowDrumMoment d r 2 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly))*(MvPolynomial.pderiv 0 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly))+
      (MvPolynomial.pderiv 1 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly))*(MvPolynomial.pderiv 1 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)) =
      mono 0 2 + mono 2 0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)) *
        (MvPolynomial.pderiv l ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)))) = 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly))*(MvPolynomial.pderiv 0 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly))+
      (MvPolynomial.pderiv 1 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly))*(MvPolynomial.pderiv 1 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)) =
      0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)) *
        (MvPolynomial.pderiv l (1 : PlanePoly)))) = 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly))*(MvPolynomial.pderiv 0 (1 : PlanePoly))+
      (MvPolynomial.pderiv 1 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly))*(MvPolynomial.pderiv 1 (1 : PlanePoly)) =
      0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)) *
        (MvPolynomial.pderiv l (MvPolynomial.X 0 : PlanePoly)))) = 2*(lowDrumMoment d r 1 0)
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly))*(MvPolynomial.pderiv 0 (MvPolynomial.X 0 : PlanePoly))+
      (MvPolynomial.pderiv 1 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly))*(MvPolynomial.pderiv 1 (MvPolynomial.X 0 : PlanePoly)) =
      (2:ℝ) • (mono 1 0) by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)) *
        (MvPolynomial.pderiv l (MvPolynomial.X 1 : PlanePoly)))) = -2*(lowDrumMoment d r 0 1)
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly))*(MvPolynomial.pderiv 0 (MvPolynomial.X 1 : PlanePoly))+
      (MvPolynomial.pderiv 1 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly))*(MvPolynomial.pderiv 1 (MvPolynomial.X 1 : PlanePoly)) =
      -(2:ℝ) • (mono 0 1) by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)) *
        (MvPolynomial.pderiv l ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)))) = 0
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly))*(MvPolynomial.pderiv 0 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly))+
      (MvPolynomial.pderiv 1 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly))*(MvPolynomial.pderiv 1 ((MvPolynomial.X 0)*(MvPolynomial.X 1) : PlanePoly)) =
      0 by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]
  · change (∑ l : Fin 2, drumEval d r ((MvPolynomial.pderiv l ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)) *
        (MvPolynomial.pderiv l ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)))) = 4*(lowDrumMoment d r 2 0) + 4*(lowDrumMoment d r 0 2)
    rw [Fin.sum_univ_two,← map_add]
    rw [show (MvPolynomial.pderiv 0 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly))*(MvPolynomial.pderiv 0 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly))+
      (MvPolynomial.pderiv 1 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly))*(MvPolynomial.pderiv 1 ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^2 : PlanePoly)) =
      (4:ℝ) • (mono 2 0) + (4:ℝ) • (mono 0 2) by simp [mono,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,pow_two] <;> ring]
    simp (disch := omega) [drumEvalMono d r hr hfit]

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.lowMassExact
#print axioms EccentricPolya.SobolevTransverse.lowEnergyExact

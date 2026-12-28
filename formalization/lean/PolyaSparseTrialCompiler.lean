import PolyaRealCoefficientMoment

/-!
# Sparse integer polynomial trial compiler

A finite list of integer monomials denotes the native MvPolynomial.
Multiplication and symbolic differentiation of the list commute with
the native operations; integration commutes with the exact normalized
real moment evaluator. This is the shared bridge for every subsequent
archived Gram matrix, rather than separate hand-written integration proofs.
-/
noncomputable section
set_option maxHeartbeats 5000000
open Set MeasureTheory
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)

structure TrialTerm where
  xdeg : ℕ
  ydeg : ℕ
  coeff : ℤ

def termPoly (t : TrialTerm) : PlanePoly :=
  MvPolynomial.C (t.coeff:ℝ)*(MvPolynomial.X 0)^t.xdeg*(MvPolynomial.X 1)^t.ydeg

def termsPoly (T : List TrialTerm) : PlanePoly := (T.map termPoly).sum

def termMul (a b : TrialTerm) : TrialTerm :=
  ⟨a.xdeg+b.xdeg,a.ydeg+b.ydeg,a.coeff*b.coeff⟩

def termsMul (A B : List TrialTerm) : List TrialTerm :=
  A.flatMap fun a => B.map (termMul a)

def termPartial (i : Fin 2) (t : TrialTerm) : TrialTerm :=
  if i=0 then ⟨t.xdeg-1,t.ydeg,t.coeff*(t.xdeg:ℤ)⟩
  else ⟨t.xdeg,t.ydeg-1,t.coeff*(t.ydeg:ℤ)⟩

def termsPartial (i : Fin 2) (T : List TrialTerm) : List TrialTerm :=
  T.map (termPartial i)

private theorem termMulPoly (a b : TrialTerm) :
    termPoly (termMul a b) = termPoly a*termPoly b := by
  simp [termPoly,termMul,pow_add,Int.cast_mul,map_mul]
  ring

private theorem termsPolyAppend (A B : List TrialTerm) :
    termsPoly (A++B)=termsPoly A+termsPoly B := by simp [termsPoly]

private theorem termsPolyMulLeft (a : TrialTerm) (B : List TrialTerm) :
    termsPoly (B.map (termMul a)) = termPoly a*termsPoly B := by
  induction B with
  | nil => simp [termsPoly]
  | cons b B ih =>
      change termPoly (termMul a b)+termsPoly (B.map (termMul a)) = termPoly a*(termPoly b+termsPoly B)
      rw [termMulPoly,ih,mul_add]

/-- List products agree exactly with native polynomial multiplication. -/
theorem termsPolyMul (A B : List TrialTerm) :
    termsPoly (termsMul A B)=termsPoly A*termsPoly B := by
  induction A with
  | nil => simp [termsMul,termsPoly]
  | cons a A ih =>
      change termsPoly (B.map (termMul a) ++ termsMul A B) = (termPoly a+termsPoly A)*termsPoly B
      rw [termsPolyAppend,termsPolyMulLeft,ih,add_mul]

private theorem termPartialPoly (i : Fin 2) (t : TrialTerm) :
    MvPolynomial.pderiv i (termPoly t) = termPoly (termPartial i t) := by
  by_cases hi : i=0
  · subst i
    simp [termPoly,termPartial,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X,Int.cast_mul,Int.cast_ofNat,map_mul,map_natCast]
    ring
  · have h1 : i=1 := by omega
    subst i
    simp [termPoly,termPartial,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X,Int.cast_mul,Int.cast_ofNat,map_mul,map_natCast]
    ring

/-- List differentiation agrees with the exact native symbolic partial. -/
theorem termsPolyPartial (i : Fin 2) (T : List TrialTerm) :
    MvPolynomial.pderiv i (termsPoly T)=termsPoly (termsPartial i T) := by
  induction T with
  | nil => simp [termsPoly,termsPartial]
  | cons t T ih =>
      change MvPolynomial.pderiv i (termPoly t+termsPoly T) =
        termPoly (termPartial i t)+termsPoly (termsPartial i T)
      rw [map_add,termPartialPoly,ih]

def termNormalized (d r : ℝ) (t : TrialTerm) : ℝ :=
  (t.coeff:ℝ)*(normalizedRealMoment 0 1 t.xdeg t.ydeg-normalizedRealMoment d r t.xdeg t.ydeg)

def termsNormalized (d r : ℝ) (T : List TrialTerm) : ℝ :=
  (T.map (termNormalized d r)).sum

private theorem actualPolyIntegrable (d r : ℝ) (p : PlanePoly) :
    IntegrableOn (polynomial p) (domain d r : Set (Point 2)) := by
  have hc := (polynomialSmooth p).continuous
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0:Point 2) 1)).mono_set
    ((domain_subset d r).trans Metric.ball_subset_closedBall)

private theorem termIntegral (d r : ℝ) (hr : 0≤r) (hfit : |d|+r<1) (t : TrialTerm) :
    (∫ x in (domain d r : Set (Point 2)), polynomial (termPoly t) x) =
      Real.pi*termNormalized d r t := by
  have he : polynomial (termPoly t) = fun x => (t.coeff:ℝ)*
      ((x (0:Fin 2))^t.xdeg*(x (1:Fin 2))^t.ydeg) := by
    funext x
    simp [termPoly,polynomial,mul_assoc]
  rw [he,integral_const_mul,realMonomialDrumNormalized d r hr hfit]
  unfold termNormalized
  ring

/-- Every list polynomial has its true integral given by the normalized
real moment compiler. No finite coefficient identity is trusted. -/
theorem termsIntegral (d r : ℝ) (hr : 0≤r) (hfit : |d|+r<1)
    (T : List TrialTerm) :
    (∫ x in (domain d r : Set (Point 2)), polynomial (termsPoly T) x) =
      Real.pi*termsNormalized d r T := by
  induction T with
  | nil => simp [termsPoly,termsNormalized,polynomial]
  | cons t T ih =>
      change (∫ x in (domain d r : Set (Point 2)), polynomial (termPoly t+termsPoly T) x) =
        Real.pi*(termNormalized d r t+termsNormalized d r T)
      have he : polynomial (termPoly t+termsPoly T) = fun x =>
          polynomial (termPoly t) x+polynomial (termsPoly T) x := by
        funext x; simp [polynomial]
      rw [he,integral_add (actualPolyIntegrable d r _) (actualPolyIntegrable d r _),
        termIntegral d r hr hfit,ih,mul_add]

/-- Arbitrary actual mass matrix element, computed on the two input lists. -/
theorem termsMass (d r : ℝ) (hr : 0≤r) (hfit : |d|+r<1) (A B : List TrialTerm) :
    (∫ x in (domain d r : Set (Point 2)), polynomial (termsPoly A) x*polynomial (termsPoly B) x) =
      Real.pi*termsNormalized d r (termsMul A B) := by
  have he : (fun x => polynomial (termsPoly A) x*polynomial (termsPoly B) x) =
      polynomial (termsPoly (termsMul A B)) := by
    funext x
    rw [termsPolyMul]
    simp [polynomial]
  rw [he,termsIntegral d r hr hfit]

/-- Arbitrary actual Dirichlet energy element, computed by the same list
product and exact symbolic derivative, with no separate assumptions. -/
theorem termsEnergy (d r : ℝ) (hr : 0≤r) (hfit : |d|+r<1) (A B : List TrialTerm) :
    (∑ l : Fin 2, ∫ x in (domain d r : Set (Point 2)),
      polynomial (MvPolynomial.pderiv l (termsPoly A)) x *
      polynomial (MvPolynomial.pderiv l (termsPoly B)) x) =
      Real.pi*(∑ l : Fin 2, termsNormalized d r (termsMul (termsPartial l A) (termsPartial l B))) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [termsPolyPartial,termsPolyPartial,termsMass d r hr hfit]

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.termsPolyMul
#print axioms EccentricPolya.SobolevTransverse.termsPolyPartial
#print axioms EccentricPolya.SobolevTransverse.termsIntegral
#print axioms EccentricPolya.SobolevTransverse.termsMass
#print axioms EccentricPolya.SobolevTransverse.termsEnergy

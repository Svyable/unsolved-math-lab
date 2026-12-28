import PolyaFiniteGramMinMax

/-!
# Exact finite polynomial integral compiler

Map the real coordinate ring to the complex z,conj(z) coordinate ring.
Every monomial integrates by the translated disk identity already
certified in #221. This is one finite sum, independent of chosen basis
and degree, and can feed the native real Gram certificate.
-/

noncomputable section
open Set Filter MeasureTheory Complex
open scoped ComplexConjugate
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)

abbrev ComplexPoly := MvPolynomial (Fin 2) ℂ

private def zcoord (z : ℂ) : Fin 2 → ℂ := fun i => if i=0 then z else conj z

/-- Real coordinates expressed in the polynomial generators z and z̄. -/
def complexify : PlanePoly →+* ComplexPoly :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Complex.ofRealHom)
    (fun i => if i=0 then (MvPolynomial.X 0+MvPolynomial.X 1)*MvPolynomial.C (1/2)
      else (MvPolynomial.X 0-MvPolynomial.X 1)*MvPolynomial.C (1/(2*Complex.I)))

/-- Substitution agrees with evaluation of the real polynomial on the
actual donor coordinates, after casting values to ℂ. -/
theorem complexifyEval (p : PlanePoly) (z : ℂ) :
    MvPolynomial.eval (zcoord z) (complexify p) =
      (polynomial p (repr z) : ℂ) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [complexify,polynomial]
  | add p q hp hq => simpa [polynomial] using congrArg₂ (·+·) hp hq
  | mul_X p i hp =>
      have hi : MvPolynomial.eval (zcoord z) (complexify (MvPolynomial.X i)) =
          ((repr z i : ℝ) : ℂ) := by
        fin_cases i
        · simp [complexify,zcoord,Complex.orthonormalBasisOneI_repr_apply,
            Complex.re_eq_add_conj,div_eq_mul_inv]
        · simp [complexify,zcoord,Complex.orthonormalBasisOneI_repr_apply,
            Complex.im_eq_sub_conj,div_eq_mul_inv]
      simp only [map_mul,polynomial,Complex.ofReal_mul] at hp hi ⊢
      rw [hp,hi]
      simp

/-- Actual complex polynomial disk integral from its finitely supported
monomial coefficients; the disk moment routine is independent of p. -/
theorem complexPolynomialDisk (p : ComplexPoly) (d r : ℝ) :
    (∫ z in Metric.ball (d:ℂ) r, MvPolynomial.eval (zcoord z) p) =
      ∑ a ∈ p.support, p.coeff a * DiskMoments.moment d r (a 0) (a 1) := by
  classical
  have he (z : ℂ) : MvPolynomial.eval (zcoord z) p =
      ∑ a ∈ p.support, p.coeff a * (z^(a 0)*conj z^(a 1)) := by
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_congr rfl
    intro a _
    simp [Fin.prod_univ_two,zcoord]
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => (DiskMoments.integrableMonomial d r (a 0) (a 1)).const_mul _)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul]
  rfl

/-- Disk moment evaluation for a real polynomial in actual donor
coordinates, on the complex plane before orthogonal transport. -/
theorem realPolynomialDisk (p : PlanePoly) (d r : ℝ) :
    (∫ z in Metric.ball (d:ℂ) r, polynomial p (repr z)) =
      (∑ a ∈ (complexify p).support,
        (complexify p).coeff a * DiskMoments.moment d r (a 0) (a 1)).re := by
  have h := complexPolynomialDisk (complexify p) d r
  simp_rw [complexifyEval] at h
  rw [integral_complex_ofReal] at h
  exact congrArg Complex.re h

/-- The actual drum integral is the exact difference of these two finite
complex moment sums. No symbolic-generator code is trusted. -/
theorem realPolynomialDrum (p : PlanePoly) (d r : ℝ) (hfit : |d|+r<1) :
    (∫ x in (domain d r : Set (Point 2)), polynomial p x) =
      (∑ a ∈ (complexify p).support, (complexify p).coeff a *
        (DiskMoments.moment 0 1 (a 0) (a 1)-DiskMoments.moment d r (a 0) (a 1))).re := by
  have hcont : Continuous (fun z => polynomial p (repr z)) :=
    (polynomialSmooth p).continuous.comp repr.continuous
  have hi : IntegrableOn (fun z => polynomial p (repr z)) (Metric.ball (0:ℂ) 1) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set
      Metric.ball_subset_closedBall
  rw [transferIntegral,DiskMoments.drumIntegral d r hfit hi,
    ← Complex.ofReal_zero,realPolynomialDisk,realPolynomialDisk,
    ← Complex.sub_re,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ring

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.complexifyEval
#print axioms EccentricPolya.SobolevTransverse.complexPolynomialDisk
#print axioms EccentricPolya.SobolevTransverse.realPolynomialDisk
#print axioms EccentricPolya.SobolevTransverse.realPolynomialDrum

import PolyaFiniteGramMinMax

/-!
# Closed real monomial moment formula

The finite complex-coordinate binomial transform gives a degree-uniform
formula for the physical real moments. Small Gram tables can then be
checked by exact normalisation, not by trusting a symbolic generator.
-/
noncomputable section
set_option maxHeartbeats 5000000
open Set Filter MeasureTheory Complex Finset
open scoped ComplexConjugate
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)

def monomialCoeff (i j a b : ℕ) : ℂ :=
  (i.choose a : ℂ)*(j.choose b : ℂ)*(-1:ℂ)^(j-b) / ((2:ℂ)^i*(2*Complex.I)^j)

/-- Exact pointwise binomial change from X,Y to z,z̄. -/
theorem realMonomialPoint (z : ℂ) (i j : ℕ) :
    ((z.re^i*z.im^j : ℝ) : ℂ) =
      ∑ a ∈ Finset.range (i+1), ∑ b ∈ Finset.range (j+1),
        monomialCoeff i j a b * (z^(a+b)*conj z^((i-a)+(j-b))) := by
  push_cast
  rw [Complex.re_eq_add_conj,Complex.im_eq_sub_conj,div_pow,div_pow,div_mul_div_comm,
    sub_eq_add_neg,add_pow,add_pow,Finset.sum_mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  unfold monomialCoeff
  rw [show -conj z=(-1:ℂ)*conj z by ring,mul_pow,pow_add,pow_add]
  ring

/-- Exact actual real monomial disk integral in complex moment coordinates. -/
theorem realMonomialDisk (d r : ℝ) (i j : ℕ) :
    (∫ z in Metric.ball (d:ℂ) r, z.re^i*z.im^j) =
      (∑ a ∈ Finset.range (i+1), ∑ b ∈ Finset.range (j+1),
        monomialCoeff i j a b * DiskMoments.moment d r (a+b) ((i-a)+(j-b))).re := by
  have hm (a b : ℕ) : IntegrableOn
      (fun z : ℂ => monomialCoeff i j a b * (z^(a+b)*conj z^((i-a)+(j-b))))
      (Metric.ball (d:ℂ) r) :=
    (DiskMoments.integrableMonomial d r (a+b) ((i-a)+(j-b))).const_mul _
  have hf (a : ℕ) : IntegrableOn (fun z : ℂ => ∑ b ∈ Finset.range (j+1),
      monomialCoeff i j a b * (z^(a+b)*conj z^((i-a)+(j-b)))) (Metric.ball (d:ℂ) r) :=
    integrable_finsetSum _ (fun b _ => hm a b)
  have hz : (∫ z in Metric.ball (d:ℂ) r,
      ((z.re^i*z.im^j : ℝ) : ℂ)) =
      ∑ a ∈ Finset.range (i+1), ∑ b ∈ Finset.range (j+1),
        monomialCoeff i j a b * DiskMoments.moment d r (a+b) ((i-a)+(j-b)) := by
    simp_rw [realMonomialPoint]
    rw [integral_finsetSum _ (fun a _ => hf a)]
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum _ (fun b _ => hm a b)]
    apply Finset.sum_congr rfl
    intro b _
    rw [integral_const_mul]
    rfl
  rw [integral_complex_ofReal] at hz
  exact congrArg Complex.re hz

/-- Degree-uniform actual real monomial integral on the eccentric drum. -/
theorem realMonomialDrum (d r : ℝ) (i j : ℕ) (hfit : |d|+r<1) :
    (∫ x in (domain d r : Set (Point 2)), (x (0:Fin 2))^i*(x (1:Fin 2))^j) =
      (∑ a ∈ Finset.range (i+1), ∑ b ∈ Finset.range (j+1),
        monomialCoeff i j a b *
          (DiskMoments.moment 0 1 (a+b) ((i-a)+(j-b))-
            DiskMoments.moment d r (a+b) ((i-a)+(j-b)))).re := by
  have hcont : Continuous (fun z : ℂ => z.re^i*z.im^j) := by fun_prop
  have hi : IntegrableOn (fun z : ℂ => z.re^i*z.im^j) (Metric.ball (0:ℂ) 1) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set
      Metric.ball_subset_closedBall
  rw [transferIntegral]
  simp only [Complex.orthonormalBasisOneI_repr_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [DiskMoments.drumIntegral d r hfit hi,← Complex.ofReal_zero,
    realMonomialDisk,realMonomialDisk,← Complex.sub_re,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.realMonomialPoint
#print axioms EccentricPolya.SobolevTransverse.realMonomialDisk
#print axioms EccentricPolya.SobolevTransverse.realMonomialDrum

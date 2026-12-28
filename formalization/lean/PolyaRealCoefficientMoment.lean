import PolyaRealMonomial

/-!
# Real normalized polynomial moment compiler

All disk moments at real center and radius have real complex values.
The only complex coefficient is the fixed power of I; its real part is
an exact four-cycle. This removes complex arithmetic from all subsequent
finite symbolic moment checks, including arbitrary degrees.
-/
noncomputable section
set_option maxHeartbeats 5000000
open Set Filter MeasureTheory Complex
open scoped ComplexConjugate
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)

def realComplexMoment (d r : ℝ) (i j : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (min i j+1),
    (i.choose t : ℝ)*(j.choose t : ℝ)*d^(i+j-2*t)*r^(2*t+2)/(t+1)

theorem complexMomentReal (d r : ℝ) (i j : ℕ) (hr : 0≤r) :
    DiskMoments.moment d r i j =
      ((Real.pi*realComplexMoment d r i j : ℝ) : ℂ) := by
  rw [DiskMoments.translated d r i j hr]
  unfold realComplexMoment
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- The entire imaginary unit tariff is a four-cycle, no numerical phase. -/
def realPhase (j : ℕ) : ℝ :=
  if j%4=0 then 1 else if j%4=2 then -1 else 0

theorem phaseExact (j : ℕ) :
    ((Complex.I^j)⁻¹).re = realPhase j := by
  have hI3 : Complex.I^3 = -Complex.I := by
    rw [show 3=2+1 by decide,pow_add,Complex.I_sq,pow_one]
    ring
  have hI4 : Complex.I^4 = 1 := by
    rw [show 4=2+2 by decide,pow_add,Complex.I_sq]
    norm_num
  have he : Complex.I^j = Complex.I^(j%4) := by
    calc
      _ = Complex.I^(j%4+4*(j/4)) := congrArg (fun n : ℕ => Complex.I^n) (Nat.mod_add_div j 4).symm
      _ = _ := by rw [pow_add,pow_mul,hI4,one_pow,mul_one]
  rw [he]
  unfold realPhase
  generalize hh : j%4 = k
  have hk : k<4 := hh ▸ Nat.mod_lt j (by decide)
  interval_cases k <;> norm_num [Complex.I_sq,hI3,Complex.inv_re,Complex.normSq_apply]

def realBinomialCoeff (i j a b : ℕ) : ℝ :=
  (i.choose a : ℝ)*(j.choose b : ℝ)*(-1:ℝ)^(j-b)/(2:ℝ)^(i+j)

private theorem monomialCoeffFactor (i j a b : ℕ) :
    monomialCoeff i j a b =
      ((realBinomialCoeff i j a b : ℝ):ℂ)*(Complex.I^j)⁻¹ := by
  unfold monomialCoeff realBinomialCoeff
  push_cast
  rw [mul_pow,← mul_assoc,← pow_add,div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv]
  ring

private theorem finiteRe {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum Complex.reCLM f s

/-- Normalized real moment evaluator, independent of degree or basis. -/
def normalizedRealMoment (d r : ℝ) (i j : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (i+1), ∑ b ∈ Finset.range (j+1),
    realPhase j*realBinomialCoeff i j a b *
      realComplexMoment d r (a+b) ((i-a)+(j-b))

theorem realMonomialNormalized (d r : ℝ) (hr : 0≤r) (i j : ℕ) :
    (∫ z in Metric.ball (d:ℂ) r, z.re^i*z.im^j) =
      Real.pi*normalizedRealMoment d r i j := by
  rw [realMonomialDisk]
  unfold normalizedRealMoment
  rw [Finset.mul_sum,finiteRe]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum,finiteRe]
  apply Finset.sum_congr rfl
  intro b _
  rw [monomialCoeffFactor,complexMomentReal d r _ _ hr]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,add_zero,zero_add,phaseExact]
  ring

/-- Actual normalized real disk difference on the native physical drum. -/
theorem realMonomialDrumNormalized (d r : ℝ) (hr : 0≤r) (hfit : |d|+r<1)
    (i j : ℕ) :
    (∫ x in (domain d r : Set (Point 2)), (x (0:Fin 2))^i*(x (1:Fin 2))^j) =
      Real.pi*(normalizedRealMoment 0 1 i j-normalizedRealMoment d r i j) := by
  have hcont : Continuous (fun z : ℂ => z.re^i*z.im^j) := by fun_prop
  have hi : IntegrableOn (fun z : ℂ => z.re^i*z.im^j) (Metric.ball (0:ℂ) 1) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set
      Metric.ball_subset_closedBall
  rw [transferIntegral]
  simp only [Complex.orthonormalBasisOneI_repr_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [DiskMoments.drumIntegral d r hfit hi,← Complex.ofReal_zero,
    realMonomialNormalized 0 1 (by norm_num),realMonomialNormalized d r hr]
  ring

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.complexMomentReal
#print axioms EccentricPolya.SobolevTransverse.phaseExact
#print axioms EccentricPolya.SobolevTransverse.realMonomialNormalized
#print axioms EccentricPolya.SobolevTransverse.realMonomialDrumNormalized

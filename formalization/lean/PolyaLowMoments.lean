import PolyaRealMonomial

/-!
# Exact low-degree real moments used by the early #217 trial spaces
-/
noncomputable section
set_option maxHeartbeats 16000000
open Set MeasureTheory Complex
open scoped ComplexConjugate
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)

def lowDiskMoment (d r : ℝ) : ℕ → ℕ → ℝ
  | 0,0 => Real.pi*r^2
  | 1,0 => Real.pi*d*r^2
  | 2,0 => Real.pi*(d^2*r^2+r^4/4)
  | 0,2 => Real.pi*r^4/4
  | 3,0 => Real.pi*(d^3*r^2+3*d*r^4/4)
  | 1,2 => Real.pi*d*r^4/4
  | 4,0 => Real.pi*(d^4*r^2+3*d^2*r^4/2+r^6/8)
  | 2,2 => Real.pi*(d^2*r^4/4+r^6/24)
  | 0,4 => Real.pi*r^6/8
  | _,_ => 0

/-- Complete disk table through total degree four, obtained by the exact
binomial-moment compiler. Odd transverse moments are zero. -/
theorem lowDiskMomentExact (d r : ℝ) (hr : 0≤r) (i j : ℕ) (hij : i+j≤4) :
    (∫ z in Metric.ball (d:ℂ) r, z.re^i*z.im^j) = lowDiskMoment d r i j := by
  rw [realMonomialDisk]
  simp_rw [DiskMoments.translated d r _ _ hr]
  have hi : i≤4 := by omega
  have hj : j≤4 := by omega
  have hI3 : Complex.I^3 = -Complex.I := by
    rw [show 3=2+1 by decide,pow_add,Complex.I_sq,pow_one]
    ring
  have hI4 : Complex.I^4 = 1 := by
    rw [show 4=2+2 by decide,pow_add,Complex.I_sq]
    norm_num
  have hc : Nat.choose 4 2=6 := by decide
  interval_cases i <;> interval_cases j
  all_goals try omega
  all_goals
    norm_num [lowDiskMoment,monomialCoeff,Finset.sum_range_succ,Complex.div_re,Complex.div_im,
      Complex.mul_re,Complex.mul_im,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.I_sq,hI3,hI4,hc,← Complex.ofReal_pow]
  all_goals ring
  all_goals norm_num [Complex.I_sq,hI3,hI4,Complex.mul_re,Complex.mul_im]
  all_goals ring

/-- The signed disk subtraction table in physical donor coordinates. -/
def lowDrumMoment (d r : ℝ) (i j : ℕ) : ℝ :=
  lowDiskMoment 0 1 i j-lowDiskMoment d r i j

theorem lowDrumMomentExact (d r : ℝ) (hr : 0≤r) (hfit : |d|+r<1)
    (i j : ℕ) (hij : i+j≤4) :
    (∫ x in (domain d r : Set (Point 2)), (x (0:Fin 2))^i*(x (1:Fin 2))^j) =
      lowDrumMoment d r i j := by
  rw [transferIntegral]
  simp only [Complex.orthonormalBasisOneI_repr_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hcont : Continuous (fun z : ℂ => z.re^i*z.im^j) := by fun_prop
  have hi : IntegrableOn (fun z : ℂ => z.re^i*z.im^j) (Metric.ball (0:ℂ) 1) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set
      Metric.ball_subset_closedBall
  rw [DiskMoments.drumIntegral d r hfit hi,← Complex.ofReal_zero,
    lowDiskMomentExact 0 1 (by norm_num) i j hij,lowDiskMomentExact d r hr i j hij]
  rfl

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.lowDiskMomentExact
#print axioms EccentricPolya.SobolevTransverse.lowDrumMomentExact

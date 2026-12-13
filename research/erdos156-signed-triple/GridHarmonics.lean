module
public import ComplexBridge

@[expose] public section

namespace Erdos156MomentDeficit
open scoped BigOperators ComplexConjugate

/-- An elementary geometric telescoping identity, including z=1. -/
theorem grid_geometric_telescoping (z : ℂ) (n : ℕ) :
    (z - 1) * (∑ i ∈ Finset.range n, z ^ (i + 1)) = z * (z ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ z n, pow_succ z (n+1)]
    ring

def gridRoot (N : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((t / (N : ℝ) : ℝ) : ℂ))

theorem gridPhase_eq_power (N : ℕ) (t : ℝ) (i : ℕ) :
    fourierPhase t (gridPoint N i) = gridRoot N t ^ (i+1) := by
  unfold fourierPhase gridPoint gridRoot
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem gridRoot_pow (N : ℕ) (t : ℝ) (hN : 0 < N) :
    gridRoot N t ^ N = Complex.exp (Complex.I * (t : ℂ)) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have he : (N : ℝ) * (t / (N : ℝ)) = t := by field_simp
  unfold gridRoot
  rw [← Complex.exp_nat_mul]
  have hec := congrArg Complex.ofReal he
  push_cast at hec
  push_cast
  congr 1
  calc
    (N : ℂ) * (Complex.I * ((t : ℂ) / (N : ℂ))) =
        Complex.I * ((N : ℂ) * ((t : ℂ) / (N : ℂ))) := by ring
    _ = _ := by rw [hec]

theorem gridRoot_norm (N : ℕ) (t : ℝ) : ‖gridRoot N t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem grid_fourier_on (N : ℕ) (T : Finset ℚ)
    (hT : (Finset.range N).image (gridPoint N) ⊆ T) (t : ℝ) :
    complexExpect T (gridLaw N) (fourierPhase t) =
      ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i ∈ Finset.range N, gridRoot N t ^ (i+1) := by
  unfold gridLaw
  rw [complexExpect_push (Finset.range N) T (gridWeight N) (gridPoint N) (fourierPhase t)
    (fun _ hi ↦ hT (Finset.mem_image_of_mem (gridPoint N) hi))]
  simp [complexExpect, gridWeight, fourierCast, gridPhase_eq_power, Finset.mul_sum]

/-- The second harmonic of the actual N-point uniform grid vanishes. -/
theorem grid_fourier_second_zero (N : ℕ) (T : Finset ℚ)
    (hT : (Finset.range N).image (gridPoint N) ⊆ T) (hN : 2 ≤ N) :
    complexExpect T (gridLaw N) (fourierPhase (2 * Real.pi)) = 0 := by
  have hn : 0 < N := by omega
  have hnR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < N := by positivity
  let z := gridRoot N (2 * Real.pi)
  have hpow : z ^ N = 1 := by
    rw [show z = gridRoot N (2 * Real.pi) from rfl, gridRoot_pow N _ hn]
    simpa [mul_comm Complex.I] using Complex.exp_two_pi_mul_I
  have hne : z - 1 ≠ 0 := by
    have hs : 0 < Real.sin (Real.pi / (N : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · apply (div_lt_iff₀ hnpos).mpr
        nlinarith only [hnR, Real.pi_pos, mul_nonneg (sub_nonneg.mpr hnR) Real.pi_pos.le]
    have heq : (2 * Real.pi / (N : ℝ)) / 2 = Real.pi / (N : ℝ) := by ring
    have hnorm : ‖z - 1‖ = ‖2 * Real.sin (Real.pi / (N : ℝ))‖ := by
      unfold z gridRoot
      rw [Complex.norm_exp_I_mul_ofReal_sub_one, heq]
    intro hz
    rw [hz, norm_zero, Real.norm_of_nonneg (by positivity)] at hnorm
    linarith only [hnorm, hs]
  have htel := grid_geometric_telescoping z N
  rw [hpow, sub_self, mul_zero] at htel
  have hs := (mul_eq_zero.mp htel).resolve_left hne
  rw [grid_fourier_on N T hT]
  change _ * (∑ i ∈ Finset.range N, z ^ (i+1)) = 0
  rw [hs, mul_zero]

/-- The first harmonic of the actual grid has norm at least 7/11.
Use telescoping and the chord bound, rather than importing an exact sine quotient. -/
theorem grid_fourier_first_lower (N : ℕ) (T : Finset ℚ)
    (hT : (Finset.range N).image (gridPoint N) ⊆ T) (hN : 0 < N) :
    (7 / 11 : ℝ) ≤ ‖complexExpect T (gridLaw N) (fourierPhase Real.pi)‖ := by
  have hn : (0 : ℝ) < N := by positivity
  let z := gridRoot N Real.pi
  let S := ∑ i ∈ Finset.range N, z ^ (i+1)
  have hpow : z ^ N = -1 := by
    rw [show z = gridRoot N Real.pi from rfl, gridRoot_pow N _ hN]
    simpa [mul_comm Complex.I] using Complex.exp_pi_mul_I
  have htel : (z - 1) * S = z * (-1 - 1) := by
    rw [← hpow]
    exact grid_geometric_telescoping z N
  have hnorm := congrArg (fun x : ℂ ↦ ‖x‖) htel
  simp only [norm_mul, show ‖z‖ = 1 from gridRoot_norm N Real.pi, one_mul] at hnorm
  have htwo : ‖(-1 : ℂ) - 1‖ = (2 : ℝ) := by norm_num
  rw [htwo] at hnorm
  have hchord : ‖z - 1‖ ≤ Real.pi / (N : ℝ) := by
    unfold z gridRoot
    have hh := Complex.norm_exp_I_mul_ofReal_sub_one_le
      (x := Real.pi / (N : ℝ))
    simpa only [Real.norm_of_nonneg (div_nonneg Real.pi_pos.le hn.le)] using hh
  have hpi : Real.pi ≤ (22 / 7 : ℝ) := by linarith [Real.pi_lt_d4]
  have hb : ‖z - 1‖ ≤ (22 / 7 : ℝ) / N :=
    hchord.trans (div_le_div_of_nonneg_right hpi hn.le)
  have hmul := mul_le_mul_of_nonneg_right hb (norm_nonneg S)
  have hlarge : (2 : ℝ) ≤ (22 / 7) * (‖S‖ / (N : ℝ)) := by
    rw [hnorm] at hmul
    calc
      _ ≤ (22 / 7 : ℝ) / N * ‖S‖ := hmul
      _ = _ := by ring
  rw [grid_fourier_on N T hT]
  change (7 / 11 : ℝ) ≤ ‖((1 / (N : ℝ) : ℝ) : ℂ) * S‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have he : (1 / (N : ℝ)) * ‖S‖ = ‖S‖ / N := by ring
  rw [he]
  linarith only [hlarge]

end Erdos156MomentDeficit

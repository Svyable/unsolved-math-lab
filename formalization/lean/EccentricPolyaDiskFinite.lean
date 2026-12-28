import EccentricPolyaDiskBand
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 2600000
variable {u v : ℝ → ℝ} {l b x : ℝ} {n : ℕ}


/-- An explicit envelope on a bounded interval. This uses the radial
grid, so its constant grows with the endpoint. -/
theorem finiteEnvelope (one : 1 ≤ x) (top : x ≤ 10^24) :
    |error x|^11 ≤ (5*10^33:ℝ)^11*x^7 := by
  have xp : 0 < x := by linarith
  by_cases sm : x ≤ 100
  · have e := boxError xp.le 100 (by decide) (by simpa using sm)
    push_cast at e
    have v : |error x| ≤ 5*10^33 := by linarith only [e]
    exact (pow_le_pow_left₀ (abs_nonneg _) v 11).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one))
  have e := boxError xp.le ⌈x⌉₊ (Nat.ceil_pos.mpr xp) (Nat.le_ceil _)
  have u : (⌈x⌉₊:ℝ) ≤ 101/100*x := by linarith only [sm,Nat.ceil_lt_add_one xp.le]
  have v : |error x| ≤ 9*x^2 := by
    linarith only [e,u,pow_le_pow_left₀ (Nat.cast_nonneg _) u 2,
      mul_le_mul_of_nonneg_right (le_of_not_ge sm) xp.le,xp.le]
  apply (pow_le_pow_left₀ (abs_nonneg _) v 11).trans
  rw [mul_pow,← pow_mul,show 2*11 = 15+7 from rfl,pow_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [pow_le_pow_left₀ xp.le top 15]

/-- The constant mode forces C ≥ 4 for the full-frequency envelope. -/
theorem constantFloor {C : ℝ} (bound : ∀ t : ℝ, 0 < t → t ≤ 1 → |error t| ≤ C) :
    4 ≤ C := by
  have h (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 4-t^2-2*t ≤ C := by
    have w := (abs_le.mp (bound t ht.1 ht.2.le)).2
    unfold error at w
    rw [firstBand ht.1 ht.2.le] at w
    simpa using w
  have c : Continuous (fun t : ℝ => 4-t^2-2*t) := by fun_prop
  have e := c.continuousWithinAt.closure_le
    (show (0:ℝ) ∈ closure (Ioo (0:ℝ) 1) by rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.mpr zero_le_one)
    continuousWithinAt_const h
  simpa using e

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.finiteEnvelope
#print axioms EccentricPolya.Disk.constantFloor

import EccentricPolyaDiskWeyl
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory Disk
set_option maxHeartbeats 3200000
variable {d r t C : ℝ} {k : ℕ}

variable {x y s : ℝ}

/-- A margin of three count units in the normalization 4D. -/
def SampleTail (C : ℝ) : Prop :=
  ∀ n : ℕ, 10^48 ≤ n →
    (|Disk.error (√(n:ℝ))|+3)^11 ≤ C^11*(√((n:ℝ)-1))^7

theorem sampleBound (large : 1 ≤ C) (sample : SampleTail C)
    {n : ℕ} (huge : 10^48 ≤ n) (le : (n:ℝ)-1 ≤ x^2) (xp : 0 ≤ x) :
    (|Disk.error (√(n:ℝ))|+3)^11 ≤ C^11*x^7 := by
  have cp : 0 < C := by linarith
  have e := sqrt_le_sqrt le
  rw [sqrt_sq xp] at e
  exact (sample n huge).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sqrt_nonneg _) e 7) (by positivity))

/-- Monotonicity suffices even at a multiple radial eigenvalue. -/
theorem sampleTailEstimate (large : 1 ≤ C) (sample : SampleTail C) : TailEstimate C := by
  intro x big
  have xp : 1 ≤ x := by linarith
  have p : 0 ≤ x := by linarith
  let n := ⌊x^2⌋₊
  have h : 10^48 ≤ n := by
    apply Nat.le_floor
    push_cast
    linarith only [pow_le_pow_left₀ (by norm_num) big 2]
  have l : (n:ℝ) ≤ x^2 := Nat.floor_le (by positivity)
  have r : x^2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have a := sqrt_le_sqrt l
  have b := sqrt_le_sqrt r.le
  rw [sqrt_sq p] at a b
  rcases le_total 0 (Disk.error x) with good|bad
  · have q : √(n+1:ℝ) ≤ x+1 := by
      apply le_of_sq_le_sq _ (by positivity : 0 ≤ x+1)
      rw [sq_sqrt (by positivity)]
      linarith
    have u : (Disk.count x:ℝ) ≤ (Disk.count (√(n+1:ℝ)):ℝ) := by
      exact_mod_cast Disk.monotone p b
    have z : |Disk.error x| ≤ |Disk.error (√((n+1:ℕ):ℝ))|+3 := by
      rw [abs_of_nonneg good,Nat.cast_succ]
      have t := le_abs_self (Disk.error (√(n+1:ℝ)))
      unfold Disk.error at t ⊢
      linarith only [u,t,l,q,sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1)]
    exact (pow_le_pow_left₀ (abs_nonneg _) z 11).trans
      (sampleBound large sample (by omega) (by push_cast; linarith) p)
  · have q : x ≤ √(n:ℝ)+1 := by
      apply le_of_sq_le_sq _ (by positivity : 0 ≤ √(n:ℝ)+1)
      nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),sqrt_nonneg (n:ℝ)]
    have u : (Disk.count (√(n:ℝ)):ℝ) ≤ (Disk.count x:ℝ) := by
      exact_mod_cast Disk.monotone (sqrt_nonneg _) a
    have z : |Disk.error x| ≤ |Disk.error (√(n:ℝ))|+3 := by
      rw [abs_of_nonpos bad]
      have t := neg_le_abs (Disk.error (√(n:ℝ)))
      unfold Disk.error at t ⊢
      linarith only [u,t,r,q,sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
    exact (pow_le_pow_left₀ (abs_nonneg _) z 11).trans
      (sampleBound large sample h (by linarith) p)

theorem sampleScale (large : 1 ≤ C) (sample : SampleTail C) (big : 10^7 ≤ y)
    (n : ℕ) (le : (n:ℝ)-1 ≤ (y^11)^2) : |Disk.error (√(n:ℝ))|+3 ≤ C*y^7 := by
  have cp : 0 < C := by linarith
  have yp : 0 < y := by linarith
  by_cases huge : 10^48 ≤ n
  · apply le_of_pow_le_pow_left₀ (by decide : 11 ≠ (0:ℕ)) (by positivity : 0 ≤ C*y^7)
    rw [mul_pow,← pow_mul,show 7*11 = 11*7 from rfl,pow_mul]
    exact sampleBound large sample huge le (by positivity)
  have sm : √(n:ℝ) ≤ 10^24 := by
    apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 10^24)
    rw [sq_sqrt (by positivity)]
    have w : (n:ℝ) < 10^48 := by exact_mod_cast (lt_of_not_ge huge)
    linarith only [w]
  have h := Disk.boxError (sqrt_nonneg (n:ℝ)) (10^24) (by decide)
    (by norm_num at sm ⊢; exact sm)
  push_cast at h
  linarith only [h,pow_le_pow_left₀ (by norm_num) big 7,
    mul_le_mul_of_nonneg_right large (show 0 ≤ y^7 by positivity)]

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.sampleTailEstimate
#print axioms EccentricPolya.Ring.sampleScale

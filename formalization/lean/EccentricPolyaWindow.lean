import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Disk count envelopes at the Pólya threshold. D(t) counts frequencies
strictly below 2√t. Endpoint data are external to this soundness theorem. -/
namespace EccentricPolya.Window

inductive Cover (D : ℝ → ℕ) (k : ℕ) : ℝ → ℝ → Prop where
  | leaf {l u : ℝ} (gap : k + D u < D ((k : ℝ)+l)) : Cover D k l u
  | split {l m u : ℝ} (left : Cover D k l m) (right : Cover D k m u) :
      Cover D k l u

variable {D : ℝ → ℕ} {k : ℕ} {l u t : ℝ}

theorem sound (mono : Monotone D) (cert : Cover D k l u)
    (lo : l ≤ t) (hi : t ≤ u) :
    k + D t < D ((k : ℝ)+t) := by
  induction cert with
  | @leaf a b gap =>
    have h₁ := mono hi
    have h₂ := mono (show (k : ℝ)+a ≤ (k : ℝ)+t by linarith)
    omega
  | @split a m b _ _ ih jh =>
    rcases le_total t m with h | h
    · exact ih lo h
    · exact jh h hi

/-- Parameterization needs no square roots. The cut assumption counts modes
at the target energy, including the zero mode on both pieces. -/
theorem threshold {r R μ : ℝ} {N : ℕ}
    (mono : Monotone D) (cert : Cover D k 0 u)
    (hr : 0 ≤ r) (band : r ≤ R) (small : R < 1)
    (endpt : (k : ℝ)*R^2 ≤ u*(1-R^2))
    (param : t*(1-r^2) = (k : ℝ)*r^2)
    (cut : D ((k : ℝ)+t) ≤ N + D t)
    (index : k < N → μ < 4*((k : ℝ)+t)) :
    (1-r^2)*μ < 4*(k : ℝ) := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hr2 : r^2 ≤ R^2 := by nlinarith
  have hR : 0 < 1-R^2 := by nlinarith
  have hp : 0 < 1-r^2 := by linarith
  have ht : 0 ≤ t := by
    apply le_of_mul_le_mul_right _ hp
    rw [zero_mul,param]
    exact mul_nonneg hk (sq_nonneg r)
  have hu : t ≤ u := by
    apply le_of_mul_le_mul_right _ hR
    linarith only [param,endpt,mul_le_mul_of_nonneg_left hr2 hk,
      mul_le_mul_of_nonneg_left hr2 ht]
  have hn : k < N := by
    have hlt := lt_of_lt_of_le (sound mono cert ht hu) cut
    omega
  linarith only [param,mul_lt_mul_of_pos_left (index hn) hp]

/-- One lost mode blocks every subdivision of the disk-only approach. -/
theorem obstruction (mono : Monotone D) (lo : l ≤ t) (hi : t ≤ u)
    (miss : D ((k : ℝ)+t) ≤ k + D t) : ¬ Cover D k l u := by
  intro c
  exact (not_lt_of_ge miss) (sound mono c lo hi)

def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accum f n + f n

/-- The integer update used to count all angular orders. If m is positive,
a sign change between J_m and J_(m+1) adds 2m+1 to the disk total.
The extra derivative zero contributes 2 independently. -/
theorem flipLedger (n : ℕ) (zeros flips extra : ℕ → ℕ)
    (step : ∀ m, zeros m = zeros (m+1) + flips m) :
    accum (fun i => (2*i+3)*flips i + 2*extra i) n +
      (2*n+3)*zeros n =
    zeros 0 + 2*accum (fun i => zeros i + extra i) n + 2*zeros n := by
  induction n with
  | zero => simp [accum] <;> ring
  | succ n ih =>
    simp only [accum, Nat.succ_eq_add_one]
    rw [step n] at ih
    linarith only [ih]

/-- Conditional on the large-index estimate. The exclusive cutoff on
1-r ≥ 1/n needs no limiting argument. -/
theorem bandCutoff {n : ℕ} {r : ℝ}
    (band : 1 ≤ (n : ℝ)*(1-r))
    (necessary : (k : ℝ)*(1-r)^5 ≤ 2^47) :
    k < 2^47*n^5+1 := by
  have h := pow_le_pow_left₀ (zero_le_one : (0:ℝ) ≤ 1) band 5
  rw [one_pow, mul_pow] at h
  have hp := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have hq := mul_le_mul_of_nonneg_right necessary (show (0:ℝ) ≤ (n:ℝ)^5 by positivity)
  have bound : (k:ℝ) ≤ 2^47*(n:ℝ)^5 := by linarith only [hp,hq]
  apply Nat.lt_succ_of_le
  exact_mod_cast bound

end EccentricPolya.Window
#print axioms EccentricPolya.Window.bandCutoff
#print axioms EccentricPolya.Window.sound
#print axioms EccentricPolya.Window.threshold
#print axioms EccentricPolya.Window.obstruction
#print axioms EccentricPolya.Window.flipLedger

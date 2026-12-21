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
    simp only [accum]
    rw [step n] at ih ⊢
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


/-- D j is the strict disk count at energy 4j/10^6. At state a,b
we still owe the interval r² ≥ a/b. A link pays through u/t. -/
inductive Chain (D : ℕ → ℕ) (k A : ℕ) : ℕ → ℕ → Prop where
  | link {a b t u : ℕ} (pos : 0 < b)
      (reach : b*t ≤ k*b*1000000+a*t) (gap : k+D u < D t)
      (next : Chain D k A u t) : Chain D k A a b
  | finish {a b : ℕ} (pos : 0 < b) (ord : a ≤ b)
      (ang : (A*(b-a))^2*b < 16*k*k*a^3) : Chain D k A a b

theorem chainSound {F : ℕ → ℕ} {A a b : ℕ} {r μ : ℝ}
    (c : Chain F k A a b) (start : (a:ℝ) ≤ r^2*b)
    (hr : 0 < r) (small : r < 1)
    (angular : r^3*μ ≤ (A:ℝ))
    (cut : ∀ t u : ℕ, r^2*t ≤ (u:ℝ) → k+F u < F t → 1000000*μ < 4*(t:ℝ)) :
    (1-r^2)*μ < 4*(k:ℝ) := by
  have h : 0 < 1-r^2 := by nlinarith
  induction c with
  | @link a b t u pos reach gap _ ih =>
    by_cases e : r^2*t ≤ (u:ℝ)
    · have hb : (0:ℝ) < b := by exact_mod_cast pos
      have reach' : (b:ℝ)*t ≤ (k:ℝ)*b*1000000+(a:ℝ)*t := by exact_mod_cast reach
      apply lt_of_not_ge
      intro contra
      have reversed := mul_le_mul_of_nonneg_right contra (show (0:ℝ) ≤ 1000000*b by positivity)
      linarith only [reversed,reach', mul_le_mul_of_nonneg_right start (Nat.cast_nonneg t),
        mul_lt_mul_of_pos_right (cut t u e gap) (mul_pos h hb)]
    · exact ih (le_of_not_ge e)
  | @finish a b pos ord ang =>
    have hb : (0:ℝ) < b := by exact_mod_cast pos
    have ang' : ((A:ℝ)*((b:ℝ)-a))^2*b < 16*(k:ℝ)*k*(a:ℝ)^3 := by
      rw [← Nat.cast_sub ord]
      exact_mod_cast ang
    have weak := mul_le_mul_of_nonneg_left
      (show (1-r^2)*b ≤ (b:ℝ)-a by linarith) (Nat.cast_nonneg A : (0:ℝ) ≤ A)
    have sq := pow_le_pow_left₀ (by positivity) weak 2
    have cube := pow_le_pow_left₀ (Nat.cast_nonneg a : (0:ℝ) ≤ a) start 3
    have strict : ((A:ℝ)*(1-r^2))^2 < (4*(k:ℝ)*r^3)^2 := by
      apply lt_of_not_ge
      intro contra
      have reversed := mul_le_mul_of_nonneg_right contra (show (0:ℝ) ≤ (b:ℝ)^3 by positivity)
      linarith only [reversed,ang',mul_le_mul_of_nonneg_right sq hb.le,
        mul_le_mul_of_nonneg_left cube (show (0:ℝ) ≤ 16*(k:ℝ)*k by positivity)]
    have lt : (A:ℝ)*(1-r^2) < 4*(k:ℝ)*r^3 := by
      apply lt_of_not_ge
      intro hle
      exact (not_le_of_gt strict) (pow_le_pow_left₀ (by positivity) hle 2)
    apply lt_of_not_ge
    intro contra
    have reversed := mul_le_mul_of_nonneg_right contra (show (0:ℝ) ≤ r^3 by positivity)
    linarith only [reversed,lt,mul_le_mul_of_nonneg_right angular h.le]

theorem fortyOne (F : ℕ → ℕ)
    (g0 : 41 + F 2332090 < F 40207701)
    (g1 : 41 + F 7069092 < F 41811654)
    (g2 : 41 + F 11243055 < F 48910362)
    (g3 : 41 + F 16061004 < F 53186743)
    (g4 : 41 + F 23268186 < F 58421088)
    (g5 : 41 + F 32182499 < F 67820414)
    (g6 : 41 + F 40207700 < F 77442346)
    (g7 : 41 + F 44380191 < F 81570386)
    (g8 : 41 + F 48910361 < F 87844609)
    (g9 : 41 + F 55231566 < F 92121881)
    (g10 : 41 + F 66810371 < F 102242750)
    (g11 : 41 + F 78978878 < F 114820379)
    (g12 : 41 + F 92121880 < F 129505361)
    (g13 : 41 + F 98835652 < F 135350572)
    (g14 : 41 + F 111982637 < F 148619429)
    (g15 : 41 + F 125451561 < F 163708951) :
    Chain F 41 462 0 1 := by
  refine .link (by decide) (by decide) g0 ?_
  refine .link (by decide) (by decide) g1 ?_
  refine .link (by decide) (by decide) g2 ?_
  refine .link (by decide) (by decide) g3 ?_
  refine .link (by decide) (by decide) g4 ?_
  refine .link (by decide) (by decide) g5 ?_
  refine .link (by decide) (by decide) g6 ?_
  refine .link (by decide) (by decide) g7 ?_
  refine .link (by decide) (by decide) g8 ?_
  refine .link (by decide) (by decide) g9 ?_
  refine .link (by decide) (by decide) g10 ?_
  refine .link (by decide) (by decide) g11 ?_
  refine .link (by decide) (by decide) g12 ?_
  refine .link (by decide) (by decide) g13 ?_
  refine .link (by decide) (by decide) g14 ?_
  refine .link (by decide) (by decide) g15 ?_
  exact .finish (by decide) (by decide) (by decide)

end EccentricPolya.Window
#print axioms EccentricPolya.Window.chainSound
#print axioms EccentricPolya.Window.fortyOne
#print axioms EccentricPolya.Window.bandCutoff
#print axioms EccentricPolya.Window.sound
#print axioms EccentricPolya.Window.threshold
#print axioms EccentricPolya.Window.obstruction
#print axioms EccentricPolya.Window.flipLedger

import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Order.Antichain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Erdos123

def IsSnug (ε : ℝ) (A : Finset ℕ) : Prop :=
  ∃ hA : A.Nonempty, ∀ a ∈ A, (a : ℝ) < (1 + ε) * (A.min' hA : ℝ)

theorem erdos_123.variants.snug_implies_antichain :
    ∀ {ε : ℝ} {A : Finset ℕ}, 0 < ε → ε ≤ 1 → (∀ a ∈ A, 0 < a) →
      IsSnug ε A → IsAntichain (· ∣ ·) (A : Set ℕ) := by
  rintro ε A _ hε hpos ⟨hA, hsnug⟩ a ha b hb hab ⟨k, hk⟩
  change a ∈ A at ha
  change b ∈ A at hb
  have hk2 : 2 ≤ k := by
    by_contra! h
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · have := hpos b hb
      simp at hk
      omega
    · apply hab
      simpa using hk.symm
  have hm : (A.min' hA : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast A.min'_le a ha
  have hp : 0 ≤ (A.min' hA : ℝ) := by positivity
  have hka : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hpa : 0 ≤ (a : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hka hpa
  have hkr : (b : ℝ) = (a : ℝ) * (k : ℝ) := by exact_mod_cast hk
  have hupper := mul_le_mul_of_nonneg_right (show 1 + ε ≤ (2 : ℝ) by linarith) hp
  have hsn := hsnug b hb
  linarith [mul_comm (k : ℝ) (a : ℝ)]

end Erdos123

#print axioms Erdos123.erdos_123.variants.snug_implies_antichain

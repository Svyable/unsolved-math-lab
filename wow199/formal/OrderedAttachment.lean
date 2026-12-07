module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

namespace Wow199

/-- A sequence of centers with forward drift at most `d` per step. -/
inductive CenterWalk (d : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : CenterWalk d 0 x x
  | cons {n x y z : ℕ} (hxy : y ≤ x + d) (tail : CenterWalk d n y z) :
      CenterWalk d (n + 1) x z

theorem CenterWalk.drift {d n x z : ℕ} (p : CenterWalk d n x z) :
    z ≤ x + d * n := by
  induction p with
  | nil x => simp
  | @cons n x y z hxy tail ih =>
    rw [Nat.mul_succ]
    omega

/-- The ordered separator estimate from packed bounded-drift walks.
The graph-to-walk construction is a separate theorem, not encoded as an axiom. -/
theorem orderedAttachmentBound {k s b m : ℕ} (hk : 0 < k)
    (steps first last : Fin k → ℕ)
    (pack : (∑ i, (steps i + 1)) ≤ s)
    (first_le : ∀ i, first i ≤ b)
    (last_ge : ∀ i, 2 * m ≤ last i + b)
    (walks : ∀ i, CenterWalk (b - 1) (steps i) (first i) (last i)) :
    m ≤ b + ((b - 1) * (s / k - 1)) / 2 := by
  classical
  have short : ∃ i : Fin k, steps i + 1 ≤ s / k := by
    by_contra! h
    have hs : k * (s / k + 1) ≤ ∑ i : Fin k, (steps i + 1) := by
      calc
        k * (s / k + 1) = ∑ _i : Fin k, (s / k + 1) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => by have := h i; omega
    have hbad := (Nat.le_div_iff_mul_le hk).2
      (show (s / k + 1) * k ≤ s by rw [Nat.mul_comm]; exact hs.trans pack)
    omega
  obtain ⟨i, hi⟩ := short
  have hd := (walks i).drift
  have hm := Nat.mul_le_mul_left (b - 1)
    (show steps i ≤ s / k - 1 by omega)
  have hf := first_le i
  have hl := last_ge i
  omega

/-- Numeric conversion to the scattering estimate, without truncated scattering arithmetic. -/
theorem scattering_of_ordered_bound {k s b m : ℕ} (hk : 0 < k) (hks : k ≤ s)
    (hb : b ≤ 2 * k + 1) (hm : m ≤ b + ((b - 1) * (s / k - 1)) / 2) :
    m + k ≤ b + s := by
  have hquot : 1 ≤ s / k := (Nat.le_div_iff_mul_le hk).2 (by simpa using hks)
  have hbudget : k * (s / k) ≤ s := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self s k
  have hd : k * (s / k - 1) ≤ s - k := by
    have he : k * (s / k - 1) + k = k * (s / k) := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    omega
  have hmul := Nat.mul_le_mul_right (s / k - 1) (show b - 1 ≤ 2 * k by omega)
  rw [Nat.mul_assoc] at hmul
  omega

/-- Hamming motion of ordered row endpoints once the two interval endpoints are compared. -/
theorem doubledCenter_drift {p q r s d : ℕ}
    (h : (max p r - min p r) + (max q s - min q s) ≤ d) :
    r + s ≤ p + q + d := by
  omega

#print axioms CenterWalk.drift
#print axioms doubledCenter_drift
#print axioms orderedAttachmentBound
#print axioms scattering_of_ordered_bound

end Wow199

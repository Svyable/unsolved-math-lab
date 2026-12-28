import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! THIN-RINGS §2a. An explicit one-sided phase error without integration by parts. -/
namespace EccentricPolya.Phase
open Real Set
noncomputable section

def corrected (θ : ℝ → ℝ) (t : ℝ) :=
  θ t - t + (3 * cos (2 * θ t) - 4) / (36 * t)

theorem correction {θ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (ode : HasDerivAt θ (1 + sin (2 * θ t) / (6 * t)) t) :
    HasDerivAt (corrected θ)
      ((4 - 3 * cos (2 * θ t) - sin (2 * θ t)^2) / (36 * t^2)) t := by
  have h := (ode.sub (hasDerivAt_id' t)).add
    (((((ode.const_mul 2).cos).const_mul 3).sub_const 4).div
      ((hasDerivAt_id' t).const_mul 36) (by dsimp; positivity))
  convert h using 1
  all_goals try rfl
  field_simp
  ring

/-- Works for either initial phase. No avoidance of terminal crossings. -/
theorem phaseLoss {θ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ode : ∀ t ∈ Icc a b, HasDerivAt θ (1 + sin (2 * θ t) / (6 * t)) t) :
    b - a ≤ θ b - θ a + 7 / (36 * a) := by
  have h t (ht : t ∈ Icc a b) := correction (ha.trans_le ht.1) (ode t ht)
  have mono : MonotoneOn (corrected θ) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).hasDerivWithinAt)
    intro t _
    exact div_nonneg (by nlinarith [cos_le_one (2 * θ t), sin_sq_add_cos_sq (2 * θ t), sq_nonneg (1 - cos (2 * θ t))]) (by positivity)
  have hm := mono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold corrected at hm
  have l := div_le_div_of_nonneg_right
    (show -(7:ℝ) ≤ 3 * cos (2 * θ a) - 4 by linarith [neg_one_le_cos (2 * θ a)])
    (show 0 ≤ 36*a by positivity)
  rw [neg_div] at l
  have u := div_nonpos_of_nonpos_of_nonneg
    (show 3 * cos (2 * θ b) - 4 ≤ 0 by linarith [cos_le_one (2 * θ b)])
    (show 0 ≤ 36*b by linarith)
  linarith

/-- Cut at action 1/2. The Sturm interior-zero inequality may be an equality.
The domain inclusion transports the bound to free endpoints. -/
theorem strictBudget {θ : ℝ → ℝ} {a b action : ℝ} {D N : ℕ}
    (ha : 1/2 ≤ a) (hab : a ≤ b) (discard : action ≤ b-a+1/2)
    (ode : ∀ t ∈ Icc a b, HasDerivAt θ (1 + sin (2 * θ t) / (6 * t)) t)
    (zeros : θ b - θ a ≤ ((D:ℝ)+1)*π) (inc : D ≤ N) :
    action / π - 3/2 ≤ (D:ℝ) ∧ action / π - 3/2 ≤ (N:ℝ) := by
  have hp : 0 < a := by linarith
  have err : 7 / (36*a) ≤ 1/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have main : action / π - 3/2 ≤ (D:ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ pi_pos]
    linarith [phaseLoss hp hab ode, two_le_pi]
  exact ⟨main, main.trans (by exact_mod_cast inc)⟩

/-- Exact strict rounding for the constant-potential sine and cosine spectra.
The highest sine at equality is excluded, the constant cosine is included
only for positive action. -/
theorem flat (A : ℝ) :
    (∀ j : ℕ, j+1 < ⌈A / π⌉₊ ↔ ((j:ℝ)+1)*π < A) ∧
    (∀ j : ℕ, j < ⌈A / π⌉₊ ↔ (j:ℝ)*π < A) ∧
    A / π - 1 ≤ ((⌈A / π⌉₊ - 1 : ℕ) : ℝ) := by
  constructor
  · intro j
    rw [Nat.lt_ceil,lt_div_iff₀ pi_pos,Nat.cast_add,Nat.cast_one]
  constructor
  · intro j
    rw [Nat.lt_ceil,lt_div_iff₀ pi_pos]
  · have h := Nat.le_ceil (A / π)
    have l : (⌈A / π⌉₊ : ℝ) ≤ ((⌈A / π⌉₊ - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show ⌈A / π⌉₊ ≤ ⌈A / π⌉₊ - 1 + 1 by omega)
    linarith

end
end EccentricPolya.Phase
#print axioms EccentricPolya.Phase.strictBudget
#print axioms EccentricPolya.Phase.flat

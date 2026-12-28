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

/-- In action time, write u = A sin θ and u'/√q = A cos θ.
Eliminate the amplitude derivative from the two state equations. -/
theorem polar {θ A : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (nz : A t ≠ 0)
    (dA : DifferentiableAt ℝ A t) (dθ : DifferentiableAt ℝ θ t)
    (dy : HasDerivAt (fun s => A s * sin (θ s)) (A t * cos (θ t)) t)
    (dv : HasDerivAt (fun s => A s * cos (θ s))
      (-(A t * sin (θ t)) - A t * cos (θ t) / (3*t)) t) :
    HasDerivAt θ (1 + sin (2 * θ t) / (6 * t)) t := by
  have y := (dA.hasDerivAt.mul dθ.hasDerivAt.sin).unique dy
  have v := (dA.hasDerivAt.mul dθ.hasDerivAt.cos).unique dv
  have e : deriv θ t = 1 + sin (2 * θ t) / (6 * t) := by
    rw [sin_two_mul]
    have c := sin_sq_add_cos_sq (θ t)
    field_simp at v ⊢
    apply mul_left_cancel₀ nz
    linarith only [congrArg (fun r => 3*t*cos (θ t)*r) y,
      congrArg (fun r => sin (θ t)*r) v,
      congrArg (fun r => 3*t*A t*(deriv θ t-1)*r) c]
  exact e ▸ dθ.hasDerivAt

def corrected (θ : ℝ → ℝ) (t : ℝ) :=
  θ t - t + (3 * cos (2 * θ t) - 3) / (36 * t)

theorem correction {θ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (ode : HasDerivAt θ (1 + sin (2 * θ t) / (6 * t)) t) :
    HasDerivAt (corrected θ)
      ((3 - 3 * cos (2 * θ t) - sin (2 * θ t)^2) / (36 * t^2)) t := by
  have h := (ode.sub (hasDerivAt_id' t)).add
    (((((ode.const_mul 2).cos).const_mul 3).sub_const 3).div
      ((hasDerivAt_id' t).const_mul 36) (by dsimp; positivity))
  convert h using 1
  all_goals try rfl
  field_simp
  ring

/-- A Dirichlet start loses no action. The correction is initially zero
and nonpositive everywhere. Even arbitrarily small positive a is allowed. -/
theorem noLoss {θ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (start : θ a = 0)
    (ode : ∀ t ∈ Icc a b, HasDerivAt θ (1 + sin (2 * θ t) / (6 * t)) t) :
    b - a ≤ θ b := by
  have h t (ht : t ∈ Icc a b) := correction (ha.trans_le ht.1) (ode t ht)
  have mono : MonotoneOn (corrected θ) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).hasDerivWithinAt)
    intro t _
    exact div_nonneg (by nlinarith [cos_le_one (2 * θ t), sin_sq_add_cos_sq (2 * θ t), sq_nonneg (1 - cos (2 * θ t))]) (by positivity)
  have hm := mono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold corrected at hm
  rw [start, mul_zero, cos_zero, mul_one, sub_self, zero_div] at hm
  have u := div_nonpos_of_nonpos_of_nonneg
    (show 3 * cos (2 * θ b) - 3 ≤ 0 by linarith [cos_le_one (2 * θ b)])
    (show 0 ≤ 36*b by linarith)
  linarith

/-- Strict interior crossings, even without monotonicity of the raw angle.
Every positive multiple strictly below the action is attained separately. -/
theorem crossings {θ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (start : θ a = 0)
    (ode : ∀ t ∈ Icc a b, HasDerivAt θ (1 + sin (2 * θ t) / (6 * t)) t)
    {n : ℕ} (lt : (n:ℝ)*π < b-a) :
    ∃ x : Fin n → ℝ, Function.Injective x ∧
      ∀ i, x i ∈ Ioo a b ∧ θ (x i) = ((i.val:ℝ)+1)*π := by
  have cont : ContinuousOn θ (Icc a b) :=
    fun t ht => (ode t ht).continuousAt.continuousWithinAt
  have hit (i : Fin n) : ∃ t ∈ Ioo a b, θ t = ((i.val:ℝ)+1)*π := by
    have l : θ a < ((i.val:ℝ)+1)*π := by rw [start]; positivity
    have r : ((i.val:ℝ)+1)*π < θ b := by
      have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
      exact (mul_le_mul_of_nonneg_right hi pi_pos.le).trans_lt
        (lt.trans_le (noLoss ha hab start ode))
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc hab cont
      (show ((i.val:ℝ)+1)*π ∈ Icc (θ a) (θ b) from ⟨l.le,r.le⟩)
    refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,e⟩
    · intro eq; rw [eq,e] at l; exact lt_irrefl _ l
    · intro eq; rw [eq] at e; exact r.ne e.symm
  choose x hx he using hit
  refine ⟨x,?_,fun i => ⟨hx i,he i⟩⟩
  intro i j eq
  have h := he i
  rw [eq,he j] at h
  have v := add_right_cancel (mul_right_cancel₀ pi_pos.ne' h)
  exact Fin.ext (by exact_mod_cast v.symm)

/-- C₀ = 1. Work on arbitrary positive truncations of the allowed interval.
The only counting input is that distinct interior zeroes cost index.
Neither an endpoint zero nor the singular turning point is counted. -/
theorem strictBudget {action : ℝ} {D N : ℕ}
    (realize : ∀ ε : ℝ, 0 < ε → ε < action →
      ∃ (a b : ℝ) (θ : ℝ → ℝ), 0 < a ∧ a ≤ b ∧ action-ε ≤ b-a ∧ θ a = 0 ∧
        (∀ t ∈ Icc a b, HasDerivAt θ (1 + sin (2 * θ t) / (6 * t)) t) ∧
        (∀ n : ℕ, ∀ x : Fin n → ℝ, Function.Injective x →
          (∀ i, x i ∈ Ioo a b ∧ θ (x i) = ((i.val:ℝ)+1)*π) → n ≤ D))
    (inc : D ≤ N) :
    action / π - 1 ≤ (D:ℝ) ∧ action / π - 1 ≤ (N:ℝ) := by
  have main : action / π - 1 ≤ (D:ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ pi_pos]
    by_contra! lt
    let ε := (action - ((D:ℝ)+1)*π)/2
    have pos : 0 < ((D:ℝ)+1)*π := by positivity
    obtain ⟨a,b,θ,ha,hab,size,start,ode,index⟩ :=
      realize ε (by unfold ε; linarith) (by unfold ε; linarith)
    obtain ⟨x,inj,hit⟩ := crossings ha hab start ode
      (n := D+1) (by rw [Nat.cast_add,Nat.cast_one]; unfold ε at size; linarith)
    exact Nat.not_succ_le_self D (index _ x inj hit)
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
#print axioms EccentricPolya.Phase.polar

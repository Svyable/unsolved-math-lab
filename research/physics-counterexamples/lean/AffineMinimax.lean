module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators

namespace PauliMinimax

theorem signed_pow_antitone {q c : ℝ} {a b : ℕ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hc : c ≤ 1) (h : a ≤ b) : c * q ^ b ≤ q ^ a := by
  calc
    c * q ^ b ≤ 1 * q ^ b := mul_le_mul_of_nonneg_right hc (pow_nonneg hq _)
    _ = q ^ b := one_mul _
    _ ≤ q ^ a := pow_le_pow_of_le_one hq hq' h

theorem signed_profile_bound {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (a b : Fin 3 → ℕ) (c : Fin 3 → ℝ) (hab : ∀ j, a j ≤ b j)
    (hc : ∀ j, c j ≤ 1) :
    (1 + ∑ j, c j * q ^ b j) / 4 ≤ (1 + ∑ j, q ^ a j) / 4 := by
  have h : (∑ j, c j * q ^ b j) ≤ ∑ j, q ^ a j :=
    Finset.sum_le_sum (fun j _ => signed_pow_antitone hq hq' (hc j) (hab j))
  linarith

theorem finite_mixture_bound {ι : Type*} [Fintype ι]
    (p v : ι → ℝ) (M : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hn : ∑ i, p i = 1) (hv : ∀ i, v i ≤ M) : ∑ i, p i * v i ≤ M := by
  calc
    ∑ i, p i * v i ≤ ∑ i, p i * M := Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hv i) (hp i))
    _ = M := by rw [← Finset.sum_mul, hn, one_mul]

theorem balanced_fiber_cancels {S L : Type*} [Fintype S] [Fintype L]
    (score : S → L → ℝ) (χ : S → ℝ) (C : ℝ)
    (hs : ∀ s, ∑ l, score s l = C) (hχ : ∑ s, χ s = 0) :
    ∑ s, ∑ l, χ s * score s l = 0 := by
  simp_rw [← Finset.mul_sum, hs]
  rw [← Finset.sum_mul, hχ, zero_mul]

theorem nonlinear_advantage_pos {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    0 < q ^ 2 * (1 - q ^ 2) / 8 := by
  have ht : q ^ 2 < 1 := by nlinarith [mul_pos hq (sub_pos.mpr h1)]
  exact div_pos (mul_pos (pow_pos hq _) (sub_pos.mpr ht)) (by norm_num)

end PauliMinimax

#print axioms PauliMinimax.signed_pow_antitone
#print axioms PauliMinimax.signed_profile_bound
#print axioms PauliMinimax.finite_mixture_bound
#print axioms PauliMinimax.balanced_fiber_cancels
#print axioms PauliMinimax.nonlinear_advantage_pos

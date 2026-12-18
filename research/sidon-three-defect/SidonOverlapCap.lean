/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib

open Finset
open scoped BigOperators
namespace SidonDirectedShadow

section FinitePacking
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

private def indicator (E : Finset Y) (q : Y) : ℝ := if q ∈ E then 1 else 0

private theorem sum_indicator {H E : Finset Y} (sub : E ⊆ H) :
    ∑ q ∈ H, indicator E q = E.card := by
  have hf : H.filter (· ∈ E) = E := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨sub h,h⟩⟩
  unfold indicator
  rw [← sum_filter, hf]
  simp

private theorem indicator_mul (A B : Finset Y) (q : Y) :
    indicator A q * indicator B q = indicator (A ∩ B) q := by
  by_cases hA : q ∈ A <;> by_cases hB : q ∈ B <;>
    simp [indicator, hA, hB]

/-- A finite Cauchy bound for uniformly large sets with controlled pair overlaps.
The inequality is non-divided, so it includes zero or negative denominator. -/
theorem finite_overlap_cap (I : Finset X) (H : Finset Y) (V : X → Finset Y)
    (l c : ℕ) (hne : I.Nonempty)
    (hsub : ∀ x ∈ I, V x ⊆ H)
    (hsize : ∀ x ∈ I, l ≤ (V x).card)
    (hpair : ∀ x ∈ I, ∀ z ∈ I, x ≠ z → ((V x) ∩ (V z)).card ≤ c) :
    (I.card : ℝ) * ((l : ℝ)^2 - c * (H.card : ℝ)) ≤
      (H.card : ℝ) * ((l : ℝ) - c) := by
  classical
  have hex (x : X) : x ∈ I → ∃ W : Finset Y, W ⊆ V x ∧ W.card = l :=
    fun hx => Finset.exists_subset_card_eq (hsize x hx)
  let W (x : X) : Finset Y := if hx : x ∈ I then Classical.choose (hex x hx) else ∅
  have hW (x : X) (hx : x ∈ I) : W x ⊆ V x ∧ (W x).card = l := by
    simpa only [W,dif_pos hx] using Classical.choose_spec (hex x hx)
  have wH (x : X) (hx : x ∈ I) : W x ⊆ H := (hW x hx).1.trans (hsub x hx)
  let deg (q : Y) : ℝ := ∑ x ∈ I, indicator (W x) q
  have linear : ∑ q ∈ H, deg q = (I.card : ℝ) * l := by
    unfold deg
    rw [sum_comm]
    calc
      _ = ∑ _x ∈ I, (l : ℝ) := sum_congr rfl fun x hx => by rw [sum_indicator (wH x hx), (hW x hx).2]
      _ = _ := by simp
  have moment : ∑ q ∈ H, deg q ^ 2 = ∑ x ∈ I, ∑ z ∈ I, (((W x) ∩ (W z)).card : ℝ) := by
    unfold deg
    calc
      _ = ∑ q ∈ H, ∑ x ∈ I, ∑ z ∈ I, indicator (W x) q * indicator (W z) q := by
        apply sum_congr rfl
        intro q hq
        rw [pow_two, sum_mul]
        exact sum_congr rfl fun _ _ => mul_sum ..
      _ = ∑ x ∈ I, ∑ z ∈ I, ∑ q ∈ H, indicator ((W x) ∩ (W z)) q := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        rw [sum_comm]
        simp only [indicator_mul]
      _ = _ := by
        apply sum_congr rfl
        intro x hx
        apply sum_congr rfl
        intro z hz
        exact sum_indicator ((inter_subset_left).trans (wH x hx))
  have pos : 0 < (I.card : ℝ) := by exact_mod_cast hne.card_pos
  have upper (x : X) (hx : x ∈ I) :
      ∑ z ∈ I, (((W x) ∩ (W z)).card : ℝ) ≤ (l : ℝ) + ((I.card : ℝ)-1)*c := by
    let F (z : X) : ℝ := (((W x) ∩ (W z)).card : ℝ)
    change ∑ z ∈ I,F z ≤ _
    rw [← sum_erase_add I F hx]
    have ub : ∑ z ∈ I.erase x,F z ≤ ∑ _z ∈ I.erase x,(c : ℝ) := by
      apply sum_le_sum
      intro z hz
      obtain ⟨ne,hm⟩ := mem_erase.mp hz
      have sub : W x ∩ W z ⊆ V x ∩ V z :=
        inter_subset_inter (hW x hx).1 (hW z hm).1
      have bound := (card_le_card sub).trans (hpair x hx z hm ne.symm)
      change ((W x ∩ W z).card : ℝ) ≤ (c : ℝ)
      exact_mod_cast bound
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hx, Nat.cast_sub hne.card_pos, Nat.cast_one] at ub
    have fx : F x = l := by simp [F, (hW x hx).2]
    linarith
  have quad : ∑ q ∈ H, deg q ^ 2 ≤
      (I.card : ℝ) * ((l : ℝ) + ((I.card : ℝ)-1)*c) := by
    rw [moment]
    exact (sum_le_sum upper).trans_eq (by simp [mul_add])
  have cs := sum_mul_sq_le_sq_mul_sq H deg (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at cs
  rw [linear] at cs
  have hHQ : (H.card : ℝ) * (∑ q ∈ H, deg q ^ 2) ≤
      (H.card : ℝ) * ((I.card : ℝ) * ((l : ℝ) + ((I.card : ℝ)-1)*c)) :=
    mul_le_mul_of_nonneg_left quad (by positivity)
  apply (le_of_mul_le_mul_left ?_ pos)
  calc
    _ = ((I.card : ℝ) * l)^2 - (H.card : ℝ) * ((I.card : ℝ)^2*c) := by ring
    _ ≤ (H.card : ℝ) * ((I.card : ℝ) * ((l : ℝ) + ((I.card : ℝ)-1)*c)) -
        (H.card : ℝ) * ((I.card : ℝ)^2*c) := by
      apply sub_le_sub_right
      exact (show ((I.card : ℝ)*l)^2 ≤ (H.card : ℝ) * (∑ q ∈ H, deg q ^ 2) by simpa [mul_comm] using cs).trans hHQ
    _ = _ := by ring

end FinitePacking
end SidonDirectedShadow

#print axioms SidonDirectedShadow.finite_overlap_cap


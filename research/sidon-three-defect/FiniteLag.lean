import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset
namespace SidonLag

theorem tent {α : Type} (s : Finset α) (d : α → ℤ)
    (hd : Set.InjOn d ↑s) (r : ℕ) :
    ∑ i ∈ s, (r - (d i).natAbs) ≤ r*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : (s.filter (fun i => (d i).natAbs ≤ r)).card ≤ 2*r+1 := by
      have a := card_le_card_of_injOn (s := s.filter (fun i => (d i).natAbs ≤ r))
        (t := Icc (-(r : ℤ)) (r : ℤ)) d (by
          intro i hi
          have b := (mem_filter.mp hi).2
          exact mem_Icc.mpr (by omega)) (hd.mono (filter_subset _ _))
      rw [Int.card_Icc] at a
      omega
    have eq : ∀ i, r+1 - (d i).natAbs =
        (r - (d i).natAbs) + (if (d i).natAbs ≤ r then 1 else 0) := by
      intro i
      split <;> omega
    simp_rw [eq]
    rw [sum_add_distrib, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    nlinarith

theorem displacement {α : Type} (s : Finset α) (d : α → ℤ)
    (hd : Set.InjOn d ↑s) :
    s.card*s.card ≤ 4 * (∑ i ∈ s, (d i).natAbs) + 1 := by
  let r := s.card / 2
  have h := sum_le_sum (s := s) (f := fun _ => r)
    (g := fun i => (r - (d i).natAbs) + (d i).natAbs) (by intros; omega)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h
  have a : s.card = 2*r ∨ s.card = 2*r+1 := by unfold r; omega
  have b := tent s d hd r
  rcases a with e | e <;> rw [e] at h ⊢ <;> nlinarith

def edges (n m : ℕ) (holes : Finset ℕ) :=
  ((range (n-m)).filter (fun i => i ∉ holes)).filter (fun i => i+m ∉ holes)

theorem losses (n m : ℕ) (holes : Finset ℕ) :
    n ≤ (edges n m holes).card + m + 2*holes.card := by
  let s := range (n-m)
  let t := s.filter (fun i => i ∉ holes)
  have a := card_filter_add_card_filter_not (s := s) (fun i => i ∉ holes)
  have b := card_filter_add_card_filter_not (s := t) (fun i => i+m ∉ holes)
  have c : (s.filter (fun i => ¬ i ∉ holes)).card ≤ holes.card :=
    card_le_card (by intro i hi; exact not_not.mp (mem_filter.mp hi).2)
  have e : (t.filter (fun i => ¬ i+m ∉ holes)).card ≤ holes.card :=
    card_le_card_of_injOn (fun i => i+m)
      (by intro i hi; exact not_not.mp (mem_filter.mp hi).2)
      (by intro i _ j _ h; exact Nat.add_right_cancel h)
  change t.card + _ = s.card at a
  change (edges n m holes).card + _ = t.card at b
  have z : s.card = n-m := card_range _
  omega

/-- One selected mark per occupied cell. The hypothesis only needs
distinct differences for this lag, inherited from the full ruler. -/
theorem transfer (n m w : ℕ) (holes : Finset ℕ) (u : ℕ → ℤ)
    (h : Set.InjOn (fun i : ℕ =>
      ((i+m : ℕ) : ℤ)*w + u (i+m) - ((i : ℤ)*w + u i))
      ↑(edges n m holes)) :
    (n - (m + 2*holes.card))^2 ≤
      4 * (∑ i ∈ edges n m holes, (u (i+m) - u i).natAbs) + 1 := by
  have b := losses n m holes
  have a : n - (m + 2*holes.card) ≤ (edges n m holes).card := by omega
  rw [sq]
  refine (Nat.mul_le_mul a a).trans (displacement _ (fun i => u (i+m) - u i) ?_)
  intro i hi j hj e
  apply h hi hj
  simp only [Nat.cast_add, add_mul]
  dsimp at e
  omega

#print axioms tent
#print axioms displacement
#print axioms losses
#print axioms transfer
end SidonLag

namespace SidonLag
/-- Phase-summed excess occupancy for adjacent gaps g. -/
theorem phaseLoss (k w : ℕ) (g : ℕ → ℕ) (hg : Set.InjOn g ↑(range k)) :
    k*k + 4*(k*w) ≤ 8*(∑ i ∈ range k, (w - g i)) +
      4*(∑ i ∈ range k, g i) + 1 := by
  have a := displacement (range k) (fun i => (g i : ℤ) - w)
    (by intro i hi j hj e; apply hg hi hj; dsimp at e; omega)
  rw [card_range] at a
  have b := sum_congr (s₁ := range k) (s₂ := range k) rfl
    (f := fun i => ((g i : ℤ) - w).natAbs + w)
    (g := fun i => 2*(w - g i) + g i) (by intros; omega)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_id] at b
  omega
#print axioms phaseLoss
end SidonLag

namespace SidonLag
def triangle {α : Type} (s : Finset α) (d : α → ℕ) (x : ℕ) :=
  ∑ i ∈ s, (x - d i)

/-- No choice of grid origin or deletion of points. Use all positive pairs. -/
theorem curvature {α : Type} (s : Finset α) (d : α → ℕ)
    (hd : Set.InjOn d ↑s) (x w : ℕ) :
    triangle s d x + triangle s d (x+w+w) ≤
      2 * triangle s d (x+w) + w*w := by
  have h := tent s (fun i => (d i : ℤ) - ((x+w : ℕ) : ℤ))
    (by intro i hi j hj e; apply hd hi hj; dsimp at e; omega) w
  unfold triangle
  refine le_trans ?_ (Nat.add_le_add_left h _)
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  omega
#print axioms curvature
end SidonLag

/- Exact four-by-four midpoint support bound.
The collision definitions, count, lower bound, and opposite-corner injection are
adapted from HalfCut.lean at 94438986e3237d24616ca9cc1d456561792df3da.
The full-fiber occupancy estimate and sharp cap-ten theorem are the new candidate.
This file is independent of Hall/real-window transport and does not prove f3(13).
-/
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000

namespace Erdos650SharpFour

open Finset

def clashes {α : Type} [DecidableEq α] (S : Finset α) (f : α → ℕ) :=
  (S ×ˢ S).filter (fun p => f p.1 = f p.2 ∧ p.1 ≠ p.2)

private theorem clash_count {α : Type} [DecidableEq α] (S : Finset α)
    (f : α → ℕ) (B : Finset ℕ) (h : ∀ x ∈ S, f x ∈ B) :
    (clashes S f).card + S.card =
      ∑ y ∈ B, (S.filter (fun x => f x = y)).card ^ 2 := by
  let E := (S ×ˢ S).filter (fun p => f p.1 = f p.2)
  have partition : E = clashes S f ∪ S.diag := by
    ext p
    simp only [E, clashes, mem_filter, mem_product, mem_union, mem_diag]
    grind
  have disj : Disjoint (clashes S f) S.diag := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    exact (mem_filter.mp hp).2.2 (mem_diag.mp hq).2
  have cardE : E.card = (clashes S f).card + S.card := by
    rw [partition, card_union_of_disjoint disj, diag_card]
  have maps : (E : Set (α × α)).MapsTo (fun p => f p.1) B := by
    intro p hp
    exact h _ (mem_product.mp (mem_filter.mp hp).1).1
  rw [← cardE, card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro y _
  let U := S.filter (fun x => f x = y)
  have he : E.filter (fun p => f p.1 = y) = U ×ˢ U := by
    ext p
    simp only [E, U, mem_filter, mem_product]
    grind
  rw [he, card_product, pow_two]

private theorem low_clashes {α : Type} [DecidableEq α] (S : Finset α)
    (f : α → ℕ) (B : Finset ℕ) (h : ∀ x ∈ S, f x ∈ B) :
    4*S.card ≤ (clashes S f).card + 6*B.card := by
  have small (c : ℕ) : 5*c ≤ c^2 + 6 := by
    rcases le_or_gt c 2 with hle|hlt
    · have cases' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases cases' with rfl|rfl|rfl <;> decide
    · have h3 : 3 ≤ c := by omega
      nlinarith
  have hsum := Finset.sum_le_sum (s := B) (fun y _ =>
    small (S.filter (fun x => f x = y)).card)
  have sz : S.card = ∑ y ∈ B, (S.filter (fun x => f x = y)).card :=
    card_eq_sum_card_fiberwise (f := f) (s := S) (t := B) h
  rw [← Finset.mul_sum, ← sz, Finset.sum_add_distrib,
    ← clash_count S f B h, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm B.card] at hsum
  omega

/-- A sixteen-point map with at least eleven occupied fibers of size at most
four has at most eighteen ordered collisions. The estimate counts the actual
full fibers, rather than applying the coarse cap-times-surplus estimate. -/
theorem high_clashes_four {α : Type} [DecidableEq α] (S : Finset α)
    (f : α → ℕ) (hcard : S.card = 16) (ht : 11 ≤ (S.image f).card)
    (hcap : ∀ y, (S.filter (fun x => f x = y)).card ≤ 4) :
    (clashes S f).card ≤ 18 := by
  let B := S.image f
  let n (y : ℕ) := (S.filter (fun x => f x = y)).card
  let F := B.filter (fun y => n y = 4)
  have maps : ∀ x ∈ S, f x ∈ B := fun _ hx => mem_image_of_mem f hx
  have total : (∑ y ∈ B, n y) = S.card := by
    symm
    exact card_eq_sum_card_fiberwise (f := f) (s := S) (t := B) maps
  have positive (y : ℕ) (hy : y ∈ B) : 1 ≤ n y := by
    obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
    exact Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxy⟩⟩
  have full_count : (∑ y ∈ B, if n y = 4 then (1 : ℕ) else 0) = F.card := by
    rw [← Finset.sum_filter]
    simp [F]
  have lower (y : ℕ) (hy : y ∈ B) :
      1 + 3*(if n y = 4 then 1 else 0) ≤ n y := by
    by_cases hy4 : n y = 4
    · simp [hy4]
    · simpa [hy4] using positive y hy
  have upper (y : ℕ) (hy : y ∈ B) :
      (n y)^2 + 3 ≤ 4*n y + 3*(if n y = 4 then 1 else 0) := by
    have hp := positive y hy
    have hc : n y ≤ 4 := hcap y
    have cases' : n y = 1 ∨ n y = 2 ∨ n y = 3 ∨ n y = 4 := by omega
    rcases cases' with h|h|h|h <;> norm_num [h]
  have occupancy : B.card + 3*F.card ≤ S.card := by
    calc
      B.card + 3*F.card =
          ∑ y ∈ B, (1 + 3*(if n y = 4 then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, full_count]
        simp
      _ ≤ ∑ y ∈ B, n y := Finset.sum_le_sum lower
      _ = S.card := total
  have energy : (clashes S f).card + S.card + 3*B.card ≤
      4*S.card + 3*F.card := by
    calc
      (clashes S f).card + S.card + 3*B.card =
          ∑ y ∈ B, ((n y)^2 + 3) := by
        rw [Finset.sum_add_distrib, ← clash_count S f B maps]
        simp only [Finset.sum_const, Nat.nsmul_eq_mul]
        omega
      _ ≤ ∑ y ∈ B, (4*n y + 3*(if n y = 4 then 1 else 0)) :=
        Finset.sum_le_sum upper
      _ = 4*S.card + 3*F.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          total, full_count]
  have htB : 11 ≤ B.card := ht
  have few_full : F.card ≤ 1 := by omega
  omega

/-- Four points on each outer side and at most four allowed midpoints support
at most ten pairs with distinct positive gaps. No divisibility or Hall closure
assumption is imposed. The bound is sharp, as witnessed below. -/
theorem midpoint_grid_four_by_four_le_ten {α : Type} [DecidableEq α] (S : Finset α)
    (L R B : Finset ℕ) (u v z : α → ℕ)
    (hL : L.card = 4) (hR : R.card = 4) (hB : B.card ≤ 4)
    (hu : ∀ a ∈ S, u a ∈ L) (hz : ∀ a ∈ S, z a ∈ R)
    (hv : ∀ a ∈ S, v a ∈ B) (he : ∀ a ∈ S, u a + z a = 2*v a)
    (hlt : ∀ x ∈ L, ∀ y ∈ R, x < y)
    (hi : Set.InjOn (fun a => z a - u a) (S : Set α)) :
    S.card ≤ 10 := by
  by_contra hnot
  let H := L ×ˢ R
  let d (p : ℕ × ℕ) := p.2-p.1
  have hd : S.card ≤ (H.image d).card := by
    refine card_le_card_of_injOn (fun a => z a-u a) ?_ hi
    intro a ha
    exact mem_image.mpr ⟨(u a,z a),mem_product.mpr ⟨hu a ha,hz a ha⟩,rfl⟩
  have cap (y : ℕ) : (H.filter (fun p => d p = y)).card ≤ min L.card R.card := by
    have bp (p : ℕ × ℕ) (hp : p ∈ H.filter (fun p => d p = y)) :
        p.1 ∈ L ∧ p.2 ∈ R ∧ p.2 = p.1 + y := by
      obtain ⟨hm,heq⟩ := mem_filter.mp hp
      obtain ⟨h1,h2⟩ := mem_product.mp hm
      have hh := hlt _ h1 _ h2
      change p.2 - p.1 = y at heq
      exact ⟨h1,h2,by omega⟩
    apply le_min
    · refine card_le_card_of_injOn Prod.fst (fun p hp => (bp p hp).1) ?_
      intro p hp q hq heq
      have h1 := (bp p hp).2.2
      have h2 := (bp q hq).2.2
      exact Prod.ext heq (by omega)
    · refine card_le_card_of_injOn Prod.snd (fun p hp => (bp p hp).2.1) ?_
      intro p hp q hq heq
      have h1 := (bp p hp).2.2
      have h2 := (bp q hq).2.2
      exact Prod.ext (by omega) heq
  have transfer : (clashes S v).card ≤ (clashes H d).card := by
    refine card_le_card_of_injOn (fun p => ((u p.1,z p.2),(u p.2,z p.1))) ?_ ?_
    · intro p hp
      obtain ⟨hm,hv',hne⟩ := mem_filter.mp hp
      obtain ⟨h1,h2⟩ := mem_product.mp hm
      have e1 := he _ h1
      have e2 := he _ h2
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨hu _ h1,hz _ h2⟩,
        mem_product.mpr ⟨hu _ h2,hz _ h1⟩⟩,?_,?_⟩
      · change z p.2-u p.1 = z p.1-u p.2
        omega
      · intro eq
        have h3 : u p.1 = u p.2 := congrArg Prod.fst eq
        have h4 : z p.2 = z p.1 := congrArg Prod.snd eq
        apply hne
        apply hi h1 h2
        change z p.1-u p.1 = z p.2-u p.2
        omega
    · intro p hp q hq eq
      obtain ⟨hp1,hp2⟩ := mem_product.mp (mem_filter.mp hp).1
      obtain ⟨hq1,hq2⟩ := mem_product.mp (mem_filter.mp hq).1
      have u1 : u p.1 = u q.1 := congrArg Prod.fst (congrArg Prod.fst eq)
      have u2 : u p.2 = u q.2 := congrArg Prod.fst (congrArg Prod.snd eq)
      have z1 : z p.1 = z q.1 := congrArg Prod.snd (congrArg Prod.snd eq)
      have z2 : z p.2 = z q.2 := congrArg Prod.snd (congrArg Prod.fst eq)
      exact Prod.ext (hi hp1 hq1 (congrArg₂ (fun a b : ℕ => a-b) z1 u1))
        (hi hp2 hq2 (congrArg₂ (fun a b : ℕ => a-b) z2 u2))
  have hsize : H.card = 16 := by simp [H, hL, hR]
  have hcap4 (y : ℕ) : (H.filter (fun p => d p = y)).card ≤ 4 := by
    simpa [hL, hR] using cap y
  have himage : 11 ≤ (H.image d).card := by omega
  have hhi := high_clashes_four H d hsize himage hcap4
  have hlo := low_clashes S v B hv
  omega

def witnessU (i : Fin 10) : ℕ :=
  match i.val with
  | 0 => 10
  | 1 => 10
  | 2 => 4
  | 3 => 2
  | 4 => 2
  | 5 => 0
  | 6 => 4
  | 7 => 2
  | 8 => 2
  | _ => 0

def witnessZ (i : Fin 10) : ℕ :=
  match i.val with
  | 0 => 20
  | 1 => 22
  | 2 => 20
  | 3 => 20
  | 4 => 22
  | 5 => 22
  | 6 => 28
  | 7 => 28
  | 8 => 30
  | _ => 30

def witnessV (i : Fin 10) : ℕ := (witnessU i + witnessZ i) / 2

/-- Ten distinct gaps really occur on four outer points per side and four
midpoints. Thus replacing ten by nine in the theorem is false. -/
theorem sharp_witness :
    (univ : Finset (Fin 10)).card = 10 ∧
    ((univ : Finset (Fin 10)).image witnessU).card = 4 ∧
    ((univ : Finset (Fin 10)).image witnessZ).card = 4 ∧
    ((univ : Finset (Fin 10)).image witnessV).card = 4 ∧
    (∀ a : Fin 10, witnessU a + witnessZ a = 2*witnessV a) ∧
    (∀ a b : Fin 10, witnessU a < witnessZ b) ∧
    Function.Injective (fun a : Fin 10 => witnessZ a - witnessU a) := by
  decide

/-- Twelve midpoint-admissible cells on a four-by-four grid when repeated
gaps are allowed. This control shows that distinct gaps cannot be omitted. -/
def repeatedGapPair (i : Fin 12) : ℕ × ℕ :=
  match i.val with
  | 0 => (0, 24)
  | 1 => (0, 26)
  | 2 => (2, 22)
  | 3 => (2, 24)
  | 4 => (2, 26)
  | 5 => (4, 20)
  | 6 => (4, 22)
  | 7 => (4, 24)
  | 8 => (4, 26)
  | 9 => (6, 20)
  | 10 => (6, 22)
  | _ => (6, 24)

theorem repeated_gap_control :
    (univ : Finset (Fin 12)).card = 12 ∧
    ((univ : Finset (Fin 12)).image (fun i => (repeatedGapPair i).1)).card = 4 ∧
    ((univ : Finset (Fin 12)).image (fun i => (repeatedGapPair i).2)).card = 4 ∧
    ((univ : Finset (Fin 12)).image
      (fun i => ((repeatedGapPair i).1 + (repeatedGapPair i).2) / 2)).card = 4 ∧
    (∀ i : Fin 12, (repeatedGapPair i).1 + (repeatedGapPair i).2 =
      2*(((repeatedGapPair i).1 + (repeatedGapPair i).2) / 2)) ∧
    (∀ i j : Fin 12, (repeatedGapPair i).1 < (repeatedGapPair j).2) ∧
    ¬Function.Injective (fun i : Fin 12 =>
      (repeatedGapPair i).2 - (repeatedGapPair i).1) := by
  decide

#print axioms high_clashes_four
#print axioms midpoint_grid_four_by_four_le_ten
#print axioms sharp_witness
#print axioms repeated_gap_control

end Erdos650SharpFour

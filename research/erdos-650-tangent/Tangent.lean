/- Integer tangent capacities for the same outer grid.
   The collision partition and opposite-corner swap are adapted from
   Svyable/unsolved-math-lab #130, commit 2b6d02a1108ce898a26bfc9c0df38b37adc6b898.
   This module adds every integer tangent, the three-by-three bound,
   and an explicit all-tangent obstruction at thirteen. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option warningAsError true
set_option maxHeartbeats 6000000

namespace Erdos650Tangent

open Finset

/-- Ordered collisions of distinct arguments. -/
private def clashes {α : Type} [DecidableEq α] (S : Finset α) (f : α → ℕ) :=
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

/-- Every integer tangent to the convex collision count is valid. -/
private theorem low_clashes_tangent {α : Type} [DecidableEq α] (S : Finset α)
    (f : α → ℕ) (B : Finset ℕ) (h : ∀ x ∈ S, f x ∈ B) (q : ℕ) :
    2*q*S.card ≤ (clashes S f).card + q*(q+1)*B.card := by
  have small (d : ℕ) : (2*q+1)*d ≤ d^2 + q*(q+1) := by
    rcases le_or_gt d q with hd|hd
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hd
      nlinarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ d by omega)
      nlinarith
  have hsum := Finset.sum_le_sum (s := B) (fun y _ =>
    small (S.filter (fun x => f x = y)).card)
  have sz : S.card = ∑ y ∈ B, (S.filter (fun x => f x = y)).card :=
    card_eq_sum_card_fiberwise (f := f) (s := S) (t := B) h
  rw [← Finset.mul_sum, ← sz, Finset.sum_add_distrib,
    ← clash_count S f B h, Finset.sum_const, Nat.nsmul_eq_mul,
    Nat.mul_comm B.card] at hsum
  nlinarith

private theorem high_clashes {α : Type} [DecidableEq α] (S : Finset α)
    (f : α → ℕ) (k t : ℕ) (ht : t ≤ (S.image f).card)
    (hcap : ∀ y, (S.filter (fun x => f x = y)).card ≤ k) :
    (clashes S f).card + k*t ≤ k*S.card := by
  let B := S.image f
  have maps : ∀ x ∈ S, f x ∈ B := fun _ hx => mem_image_of_mem f hx
  have aux (y : ℕ) (hy : y ∈ B) :
      (S.filter (fun x => f x = y)).card ^ 2 + k ≤
      (k+1)*(S.filter (fun x => f x = y)).card := by
    obtain ⟨x,hx,he⟩ := mem_image.mp hy
    have hp := Finset.card_pos.mpr (show (S.filter (fun a => f a = y)).Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,he⟩⟩)
    nlinarith [hcap y]
  have hsum := Finset.sum_le_sum (s := B) aux
  have sz : S.card = ∑ y ∈ B, (S.filter (fun x => f x = y)).card :=
    card_eq_sum_card_fiberwise (f := f) (s := S) (t := B) maps
  rw [Finset.sum_add_distrib, ← clash_count S f B maps, Finset.sum_const,
    Nat.nsmul_eq_mul, Nat.mul_comm B.card, ← Finset.mul_sum, ← sz, Nat.add_mul, one_mul] at hsum
  have hkt : k*t ≤ k*B.card := Nat.mul_le_mul_left k ht
  omega

/-- Repeated midpoints force equal differences in the opposite corners
of the same outer grid. The grid must still carry all the distinct strides. -/
theorem opposite_corners_tangent {α : Type} [DecidableEq α] (S : Finset α)
    (L R B : Finset ℕ) (u v z : α → ℕ)
    (hu : ∀ a ∈ S, u a ∈ L) (hz : ∀ a ∈ S, z a ∈ R)
    (hv : ∀ a ∈ S, v a ∈ B) (he : ∀ a ∈ S, u a + z a = 2*v a)
    (hlt : ∀ x ∈ L, ∀ y ∈ R, x < y)
    (hi : Set.InjOn (fun a => z a - u a) (S : Set α)) (q : ℕ) :
    2*q*S.card ≤ min L.card R.card * (L.card*R.card-S.card) + q*(q+1)*B.card := by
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
  have hlo := low_clashes_tangent S v B hv q
  have hhi := high_clashes H d _ _ hd cap
  have hsize : H.card = L.card * R.card := by unfold H; rw [card_product]
  rw [hsize] at hhi
  rw [Nat.mul_sub]
  omega

/-- Three marks on each outside and at most six allowed midpoints support
at most seven selected pairs with distinct differences. -/
theorem three_by_three_at_most_seven {α : Type} [DecidableEq α] (S : Finset α)
    (L R B : Finset ℕ) (u v z : α → ℕ)
    (hu : ∀ a ∈ S, u a ∈ L) (hz : ∀ a ∈ S, z a ∈ R)
    (hv : ∀ a ∈ S, v a ∈ B) (he : ∀ a ∈ S, u a + z a = 2*v a)
    (hlt : ∀ x ∈ L, ∀ y ∈ R, x < y)
    (hi : Set.InjOn (fun a => z a - u a) (S : Set α))
    (hL : L.card = 3) (hR : R.card = 3) (hB : B.card ≤ 6) :
    S.card ≤ 7 := by
  have ht := opposite_corners_tangent S L R B u v z hu hz hv he hlt hi 1
  rw [hL, hR] at ht
  norm_num at ht
  omega

/-- The old q=2 inequality permits a scalar profile excluded by q=1. -/
theorem q_two_admits_removed_profile :
    4*8 ≤ min 3 3*(3*3-8)+6*6 ∧
      ¬ (2*8 ≤ min 3 3*(3*3-8)+2*6) := by
  decide

/-- The q=3 tangent also removes a profile admitted by q=1 and q=2. -/
theorem q_one_q_two_admit_q_three_obstruction :
    2*11 ≤ min 5 4*(5*4-11)+2*2 ∧
    4*11 ≤ min 5 4*(5*4-11)+6*2 ∧
      ¬ (6*11 ≤ min 5 4*(5*4-11)+12*2) := by
  decide

/-- A relaxed thirteen profile survives the whole tangent family.
This is a statement about scalar inequalities, not an arithmetic example. -/
theorem thirteen_profile_survives_all_tangents (q : ℕ) :
    2*q*10 ≤ min 4 4*(4*4-10)+q*(q+1)*4 := by
  by_cases h : q ≤ 3
  · have cases' : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by omega
    rcases cases' with rfl|rfl|rfl|rfl <;> decide
  · have hq : 4 ≤ q := by omega
    have hm := Nat.mul_le_mul_left q hq
    norm_num
    nlinarith

#print axioms opposite_corners_tangent
#print axioms three_by_three_at_most_seven
#print axioms q_two_admits_removed_profile
#print axioms q_one_q_two_admit_q_three_obstruction
#print axioms thirteen_profile_survives_all_tangents

end Erdos650Tangent

/- Finite projection budgets. Collision transport adapted from
Svyable/unsolved-math-lab PR #130 at 2b6d02a1108ce898a26bfc9c0df38b37adc6b898.
The all-moment lower bound and sharp 4-by-4 capacity are developed here. -/
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

set_option warningAsError true
set_option maxHeartbeats 2000000

namespace ErdosProjectionBudget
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

/- Each integer moment is useful at a different average fiber size. -/
private theorem low_clashes_moment {α : Type} [DecidableEq α] (S : Finset α)
    (f : α → ℕ) (B : Finset ℕ) (q : ℕ) (h : ∀ x ∈ S, f x ∈ B) :
    2*q*S.card ≤ (clashes S f).card + q*(q+1)*B.card := by
  have small (n : ℕ) : (2*q+1)*n ≤ n^2+q*(q+1) := by
    rcases le_total n q with hn | hn
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
      nlinarith
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
      nlinarith [Nat.le_mul_self d]
  have hsum := Finset.sum_le_sum (s := B) (fun y _ =>
    small (S.filter (fun x => f x = y)).card)
  have sz : S.card = ∑ y ∈ B, (S.filter (fun x => f x = y)).card :=
    card_eq_sum_card_fiberwise (f := f) (s := S) (t := B) h
  rw [← Finset.mul_sum, ← sz, Finset.sum_add_distrib,
    ← clash_count S f B h, Finset.sum_const, Nat.nsmul_eq_mul] at hsum
  nlinarith

/-- With at most five excess cells and fibers at most four, ordered
collisions are at most eighteen. The integer restriction saves two. -/
theorem excess_five_clashes {α : Type} [DecidableEq α] (S : Finset α)
    (f : α → ℕ) (hexcess : S.card ≤ (S.image f).card+5)
    (hcap : ∀ y, (S.filter (fun x => f x = y)).card ≤ 4) :
    (clashes S f).card ≤ 18 := by
  classical
  let B := S.image f
  let n (y : ℕ) := (S.filter (fun x => f x = y)).card
  let Z := B.filter (fun y => n y = 4)
  have maps : ∀ x ∈ S, f x ∈ B := fun _ hx => mem_image_of_mem f hx
  have pos (y : ℕ) (hy : y ∈ B) : 1 ≤ n y := by
    obtain ⟨x,hx,he⟩ := mem_image.mp hy
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,he⟩⟩
  have sz : S.card = ∑ y ∈ B, n y := card_eq_sum_card_fiberwise maps
  have flags : (∑ y ∈ B, if n y = 4 then 3 else 0) = 3*Z.card := by
    rw [← Finset.sum_filter]
    simp [Z, Nat.mul_comm]
  have lower (y : ℕ) (hy : y ∈ B) :
      1 + (if n y = 4 then 3 else 0) ≤ n y := by
    by_cases h : n y = 4
    · simp [h]
    · simp [h, pos y hy]
  have hsum := Finset.sum_le_sum (s := B) lower
  rw [Finset.sum_add_distrib, flags, ← sz] at hsum
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one] at hsum
  have zbound : Z.card ≤ 1 := by
    change S.card ≤ B.card+5 at hexcess
    omega
  have poly (y : ℕ) (hy : y ∈ B) :
      (n y)^2 + 3 ≤ 4*n y + (if n y = 4 then 3 else 0) := by
    have hn := pos y hy
    have hc := hcap y
    change n y ≤ 4 at hc
    have cases' : n y = 1 ∨ n y = 2 ∨ n y = 3 ∨ n y = 4 := by omega
    rcases cases' with h | h | h | h <;> simp [h]
  have total := Finset.sum_le_sum (s := B) poly
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, flags,
    ← Finset.mul_sum, ← sz] at total
  have square := clash_count S f B maps
  change (clashes S f).card + S.card = ∑ y ∈ B, n y ^ 2 at square
  rw [← square] at total
  simp only [sum_const, Nat.nsmul_eq_mul] at total
  change S.card ≤ B.card+5 at hexcess
  omega

private theorem outer_grid_data {α : Type} [DecidableEq α] (S : Finset α)
    (L R B : Finset ℕ) (u v z : α → ℕ)
    (hu : ∀ a ∈ S, u a ∈ L) (hz : ∀ a ∈ S, z a ∈ R)
    (_hv : ∀ a ∈ S, v a ∈ B) (he : ∀ a ∈ S, u a + z a = 2*v a)
    (hlt : ∀ x ∈ L, ∀ y ∈ R, x < y)
    (hi : Set.InjOn (fun a => z a - u a) (S : Set α)) :
    S.card ≤ ((L ×ˢ R).image (fun p => p.2-p.1)).card ∧
    (∀ y, ((L ×ˢ R).filter (fun p => p.2-p.1=y)).card ≤ min L.card R.card) ∧
    (clashes S v).card ≤ (clashes (L ×ˢ R) (fun p => p.2-p.1)).card := by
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
  exact ⟨hd,cap,transfer⟩

/-- Collision transfer plus any integer tangent of the quadratic moment.
No regularity or maximality assumption is imposed on the selected cells. -/
theorem opposite_corners_moment {α : Type} [DecidableEq α] (S : Finset α)
    (L R B : Finset ℕ) (u v z : α → ℕ) (q : ℕ)
    (hu : ∀ a ∈ S, u a ∈ L) (hz : ∀ a ∈ S, z a ∈ R)
    (hv : ∀ a ∈ S, v a ∈ B) (he : ∀ a ∈ S, u a + z a = 2*v a)
    (hlt : ∀ x ∈ L, ∀ y ∈ R, x < y)
    (hi : Set.InjOn (fun a => z a - u a) (S : Set α)) :
    2*q*S.card ≤ min L.card R.card * (L.card*R.card-S.card) +
      q*(q+1)*B.card := by
  obtain ⟨hd,cap,transfer⟩ := outer_grid_data S L R B u v z hu hz hv he hlt hi
  have hlo := low_clashes_moment S v B q hv
  have hhi := high_clashes (L ×ˢ R) (fun p => p.2-p.1) _ _ hd cap
  rw [card_product] at hhi
  rw [Nat.mul_sub]
  omega

/-- Sharp abstract capacity: at most ten distinct-gap midpoint tracks
fit into a four-by-four outer grid with at most four midpoint values. -/
theorem four_by_four_capacity {α : Type} [DecidableEq α] (S : Finset α)
    (L R B : Finset ℕ) (u v z : α → ℕ)
    (hL : L.card = 4) (hR : R.card = 4) (hB : B.card ≤ 4)
    (hu : ∀ a ∈ S, u a ∈ L) (hz : ∀ a ∈ S, z a ∈ R)
    (hv : ∀ a ∈ S, v a ∈ B) (he : ∀ a ∈ S, u a + z a = 2*v a)
    (hlt : ∀ x ∈ L, ∀ y ∈ R, x < y)
    (hi : Set.InjOn (fun a => z a - u a) (S : Set α)) : S.card ≤ 10 := by
  obtain ⟨hd,cap,transfer⟩ := outer_grid_data S L R B u v z hu hz hv he hlt hi
  by_contra! hbad
  have hexcess : (L ×ˢ R).card ≤
      ((L ×ˢ R).image (fun p => p.2-p.1)).card+5 := by
    rw [card_product, hL, hR]
    omega
  have hcap : ∀ y, ((L ×ˢ R).filter (fun p => p.2-p.1=y)).card ≤ 4 := by
    intro y
    simpa [hL,hR] using cap y
  have hh := excess_five_clashes (L ×ˢ R) (fun p => p.2-p.1) hexcess hcap
  have hl := low_clashes_moment S v B 2 hv
  omega

/-- This witness attains the abstract capacity. It is not a divisibility
neighborhood in an open three-length interval. -/
def tenCells : Finset (ℕ × ℕ) :=
  {(1,23),(1,31),(3,21),(3,23),(3,29),(3,31),(5,21),(5,29),(11,21),(11,23)}

theorem four_by_four_capacity_sharp :
    tenCells.card = 10 ∧
    (tenCells.image Prod.fst).card = 4 ∧
    (tenCells.image Prod.snd).card = 4 ∧
    (tenCells.image (fun p => (p.1+p.2)/2)).card = 4 ∧
    (tenCells.image (fun p => p.2-p.1)).card = 10 ∧
    (∀ p ∈ tenCells, p.1+p.2 = 2*((p.1+p.2)/2)) ∧
    (∀ x ∈ tenCells.image Prod.fst, ∀ y ∈ tenCells.image Prod.snd, x < y) := by
  decide

#print axioms excess_five_clashes
#print axioms opposite_corners_moment
#print axioms four_by_four_capacity
#print axioms four_by_four_capacity_sharp

end ErdosProjectionBudget

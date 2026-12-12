/- Split midpoint energy for the open 3N matching problem.
The opposite-corner injection adapts Erdos650HalfCut.opposite_corners,
Svyable/unsolved-math-lab commit 2b6d02a1108ce898a26bfc9c0df38b37adc6b898.
The variable tangent and separate midpoint inventories are the extension. -/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace Erdos650Split
open Finset

/-- Ordered collisions of distinct arguments. -/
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

/-- Integer tangent costs for repeated values. -/
theorem low_clashes_at {α : Type} [DecidableEq α] (S : Finset α)
    (f : α → ℕ) (B : Finset ℕ) (h : ∀ x ∈ S, f x ∈ B) (q : ℕ) :
    2*q*S.card ≤ (clashes S f).card + q*(q+1)*B.card := by
  have small (c : ℕ) : (2*q+1)*c ≤ c^2 + q*(q+1) := by
    rcases le_or_gt c q with hle|hgt
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
      nlinarith [Nat.zero_le (d*d)]
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ c by omega)
      nlinarith [Nat.zero_le (d*d)]
  have hsum := Finset.sum_le_sum (s := B) (fun y _ =>
    small (S.filter (fun x => f x = y)).card)
  have sz : S.card = ∑ y ∈ B, (S.filter (fun x => f x = y)).card :=
    card_eq_sum_card_fiberwise (f := f) (s := S) (t := B) h
  rw [← Finset.mul_sum, ← sz, Finset.sum_add_distrib,
    ← clash_count S f B h, Finset.sum_const, Nat.nsmul_eq_mul,
    Nat.mul_comm B.card, Nat.add_mul, one_mul] at hsum
  omega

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
theorem midpoint_clashes_upper {α : Type} [DecidableEq α] (S : Finset α)
    (L R : Finset ℕ) (u v z : α → ℕ)
    (hu : ∀ a ∈ S, u a ∈ L) (hz : ∀ a ∈ S, z a ∈ R)
    (he : ∀ a ∈ S, u a + z a = 2*v a)
    (hlt : ∀ x ∈ L, ∀ y ∈ R, x < y)
    (hi : Set.InjOn (fun a => z a - u a) (S : Set α)) :
    (clashes S v).card ≤ min L.card R.card * (L.card*R.card-S.card) := by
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
  have hhi := high_clashes H d _ _ hd cap
  have hsize : H.card = L.card * R.card := by unfold H; rw [card_product]
  rw [hsize] at hhi
  rw [Nat.mul_sub]
  omega


/-- Separate inventories strengthen the pooled midpoint bill. -/
theorem split_midpoint_energy {α : Type} [DecidableEq α] (S : Finset α)
    (L R B₀ B₁ : Finset ℕ) (u v z : α → ℕ)
    (hu : ∀ a ∈ S, u a ∈ L) (hz : ∀ a ∈ S, z a ∈ R)
    (he : ∀ a ∈ S, u a + z a = 2*v a)
    (hlt : ∀ x ∈ L, ∀ y ∈ R, x < y)
    (hi : Set.InjOn (fun a => z a - u a) (S : Set α))
    (hdisj : Disjoint B₀ B₁) (q₀ q₁ : ℕ) :
    2*q₀*(S.filter (fun a => v a ∈ B₀)).card +
      2*q₁*(S.filter (fun a => v a ∈ B₁)).card ≤
      min L.card R.card * (L.card*R.card-S.card) +
        q₀*(q₀+1)*B₀.card + q₁*(q₁+1)*B₁.card := by
  let S₀ := S.filter (fun a => v a ∈ B₀)
  let S₁ := S.filter (fun a => v a ∈ B₁)
  have h₀ := low_clashes_at S₀ v B₀ (fun _ ha => (mem_filter.mp ha).2) q₀
  have h₁ := low_clashes_at S₁ v B₁ (fun _ ha => (mem_filter.mp ha).2) q₁
  have hc : Disjoint (clashes S₀ v) (clashes S₁ v) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    have hp₀ := (mem_product.mp (mem_filter.mp hp).1).1
    have hq₁ := (mem_product.mp (mem_filter.mp hq).1).1
    exact (disjoint_left.mp hdisj) (mem_filter.mp hp₀).2 (mem_filter.mp hq₁).2
  have sub : clashes S₀ v ∪ clashes S₁ v ⊆ clashes S v := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨hm,hh⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1⟩,hh⟩
    · obtain ⟨hm,hh⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1⟩,hh⟩
  have hsum := card_le_card sub
  rw [card_union_of_disjoint hc] at hsum
  have hupper := midpoint_clashes_upper S L R u v z hu hz he hlt hi
  change 2*q₀*S₀.card + 2*q₁*S₁.card ≤ _
  omega

/-- Consecutive marks of distinct natural strides supply the distinct-gap premise. -/
theorem arithmetic_split_energy (S L R B₀ B₁ : Finset ℕ) (u v z : ℕ → ℕ)
    (hu : ∀ a ∈ S, u a ∈ L) (hz : ∀ a ∈ S, z a ∈ R)
    (hv : ∀ a ∈ S, v a = u a + a) (hstep : ∀ a ∈ S, z a = v a + a)
    (hlt : ∀ x ∈ L, ∀ y ∈ R, x < y) (hdisj : Disjoint B₀ B₁) (q₀ q₁ : ℕ) :
    2*q₀*(S.filter (fun a => v a ∈ B₀)).card +
      2*q₁*(S.filter (fun a => v a ∈ B₁)).card ≤
      min L.card R.card * (L.card*R.card-S.card) +
        q₀*(q₀+1)*B₀.card + q₁*(q₁+1)*B₁.card := by
  apply split_midpoint_energy S L R B₀ B₁ u v z hu hz
  · intro a ha
    have := hv a ha
    have := hstep a ha
    omega
  · exact hlt
  · intro a ha b hb eq
    have := hv a ha
    have := hstep a ha
    have := hv b hb
    have := hstep b hb
    omega
  · exact hdisj

#print axioms low_clashes_at
#print axioms midpoint_clashes_upper
#print axioms split_midpoint_energy
#print axioms arithmetic_split_energy
end Erdos650Split

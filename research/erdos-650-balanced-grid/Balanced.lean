/- Candidate balanced-grid refinement for Erdős #650.
Counting and opposite-corner transport adapt HalfCut.lean at
2b6d02a1108ce898a26bfc9c0df38b37adc6b898, Lab #130.
The new input is uniqueness of a full difference fiber.
Compilation status is recorded in the accompanying README and exact-head CI. -/
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option warningAsError true
set_option maxHeartbeats 6000000

namespace Erdos650Balanced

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


/-- Two full difference fibers of a nonempty square grid have the same gap.
A full fiber covers both coordinate sets, hence carries their least elements
to one another. This uses order, beyond the uniform fiber-size bound. -/
theorem full_difference_fiber_unique (L R : Finset ℕ)
    (hbal : L.card = R.card) (hpos : 0 < L.card)
    (hlt : ∀ x ∈ L, ∀ z ∈ R, x < z) (a b : ℕ)
    (ha : ((L ×ˢ R).filter (fun p => p.2-p.1 = a)).card = L.card)
    (hb : ((L ×ˢ R).filter (fun p => p.2-p.1 = b)).card = L.card) : a = b := by
  let F (y : ℕ) := (L ×ˢ R).filter (fun p => p.2-p.1 = y)
  have bp (y : ℕ) (p : ℕ × ℕ) (hp : p ∈ F y) :
      p.1 ∈ L ∧ p.2 ∈ R ∧ p.2 = p.1+y := by
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp hm
    have hh := hlt _ h1 _ h2
    exact ⟨h1,h2,by omega⟩
  have first (y : ℕ) (hy : (F y).card = L.card) :
      (F y).image Prod.fst = L := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact (bp y p hp).1
    · have inj : Set.InjOn Prod.fst (F y : Set (ℕ × ℕ)) := by
        intro p hp q hq he
        have hp' := (bp y p hp).2.2
        have hq' := (bp y q hq).2.2
        exact Prod.ext he (by omega)
      rw [card_image_iff.mpr inj,hy]
  have second (y : ℕ) (hy : (F y).card = L.card) :
      (F y).image Prod.snd = R := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact (bp y p hp).2.1
    · have inj : Set.InjOn Prod.snd (F y : Set (ℕ × ℕ)) := by
        intro p hp q hq he
        have hp' := (bp y p hp).2.2
        have hq' := (bp y q hq).2.2
        exact Prod.ext (by omega) he
      rw [card_image_iff.mpr inj,hy,hbal]
  have hL : L.Nonempty := card_pos.mp hpos
  have hR : R.Nonempty := card_pos.mp (by omega)
  have least (y : ℕ) (hy : (F y).card = L.card) :
      R.min' hR = L.min' hL + y := by
    have hleft : L.min' hL ∈ (F y).image Prod.fst := by
      rw [first y hy]
      exact min'_mem _ _
    have hright : R.min' hR ∈ (F y).image Prod.snd := by
      rw [second y hy]
      exact min'_mem _ _
    obtain ⟨p,hp,hpmin⟩ := mem_image.mp hleft
    obtain ⟨q,hq,hqmin⟩ := mem_image.mp hright
    have ep := (bp y p hp).2.2
    have eq := (bp y q hq).2.2
    have epmin := R.min'_le p.2 (bp y p hp).2.1
    have eqmin := L.min'_le q.1 (bp y q hq).1
    omega
  have ea := least a ha
  have eb := least b hb
  omega

/-- With at most one full fiber, each other nonempty fiber pays only
k-1 per excess entry. The exceptional full fiber costs k-1 once. -/
private theorem high_clashes_unique_full {α : Type} [DecidableEq α]
    (S : Finset α) (f : α → ℕ) (k t : ℕ) (hk : 0 < k)
    (ht : t ≤ (S.image f).card)
    (hcap : ∀ y, (S.filter (fun x => f x = y)).card ≤ k)
    (hfull : ∀ y z, (S.filter (fun x => f x = y)).card = k →
      (S.filter (fun x => f x = z)).card = k → y = z) :
    (clashes S f).card + (k-1)*t ≤ (k-1)*(S.card+1) := by
  classical
  obtain ⟨d,hd⟩ : ∃ d : ℕ, ∀ y, y ≠ d →
      (S.filter (fun x => f x = y)).card ≤ k-1 := by
    by_cases h : ∃ d, (S.filter (fun x => f x = d)).card = k
    · obtain ⟨d,hd⟩ := h
      refine ⟨d,fun y hne => ?_⟩
      have hc := hcap y
      have hn : (S.filter (fun x => f x = y)).card ≠ k := by
        intro he
        exact hne (hfull y d he hd)
      omega
    · refine ⟨0,fun y _ => ?_⟩
      have hc := hcap y
      have hn : (S.filter (fun x => f x = y)).card ≠ k :=
        fun he => h ⟨y,he⟩
      omega
  let B := S.image f
  have maps : ∀ x ∈ S, f x ∈ B := fun _ hx => mem_image_of_mem f hx
  have aux (y : ℕ) (hy : y ∈ B) :
      (S.filter (fun x => f x = y)).card ^ 2 + (k-1) ≤
      k*(S.filter (fun x => f x = y)).card + (if y = d then k-1 else 0) := by
    obtain ⟨x,hx,he⟩ := mem_image.mp hy
    have hp := card_pos.mpr (show (S.filter (fun a => f a = y)).Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,he⟩⟩)
    by_cases hy : y = d
    · simp only [if_pos hy]
      nlinarith [hcap y]
    · simp only [if_neg hy]
      have hs := hd y hy
      have hsub : k-1+1 = k := by omega
      nlinarith
  have hsum := Finset.sum_le_sum (s := B) aux
  have sz : S.card = ∑ y ∈ B, (S.filter (fun x => f x = y)).card :=
    card_eq_sum_card_fiberwise (f := f) (s := S) (t := B) maps
  have bonus : (∑ y ∈ B, if y = d then k-1 else 0) ≤ k-1 := by
    by_cases hdB : d ∈ B <;> simp [hdB]
  rw [Finset.sum_add_distrib, ← clash_count S f B maps,
    Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm B.card,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← sz] at hsum
  have hkt : (k-1)*t ≤ (k-1)*B.card := Nat.mul_le_mul_left (k-1) ht
  have hmul : k*S.card = (k-1)*S.card+S.card := by
    calc
      k*S.card = ((k-1)+1)*S.card := congrArg (fun n => n*S.card) (by omega)
      _ = (k-1)*S.card+S.card := by rw [Nat.add_mul,one_mul]
  rw [hmul] at hsum
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- For a square outer grid, only one difference can fill the whole diagonal.
The opposite-corner transfer therefore has a smaller exceptional cost. -/
theorem opposite_corners_balanced {α : Type} [DecidableEq α] (S : Finset α)
    (L R B : Finset ℕ) (u v z : α → ℕ)
    (hu : ∀ a ∈ S, u a ∈ L) (hz : ∀ a ∈ S, z a ∈ R)
    (hv : ∀ a ∈ S, v a ∈ B) (he : ∀ a ∈ S, u a + z a = 2*v a)
    (hlt : ∀ x ∈ L, ∀ y ∈ R, x < y)
    (hi : Set.InjOn (fun a => z a - u a) (S : Set α))
    (hbal : L.card = R.card) :
    4*S.card ≤ (L.card-1) * (L.card*R.card-S.card+1) + 6*B.card := by
  by_cases hS : S = ∅
  · simp [hS]
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  have hpos : 0 < L.card := card_pos.mpr ⟨u a,hu a ha⟩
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
  have hlo := low_clashes S v B hv
  have cap' (y : ℕ) : (H.filter (fun p => d p = y)).card ≤ L.card :=
    (cap y).trans (min_le_left _ _)
  have full : ∀ y z, (H.filter (fun p => d p = y)).card = L.card →
      (H.filter (fun p => d p = z)).card = L.card → y = z := by
    intro y z hy hz
    exact full_difference_fiber_unique L R hbal hpos hlt y z hy hz
  have hhi := high_clashes_unique_full H d L.card S.card hpos hd cap' full
  have hsize : H.card = L.card * R.card := by unfold H; rw [card_product]
  have hcard : S.card ≤ L.card*R.card := by
    have hh := hd.trans (card_image_le (s := H) (f := d))
    simpa [hsize] using hh
  have hmul := Nat.mul_le_mul_left (L.card-1) hcard
  rw [hsize,Nat.mul_add,Nat.mul_one] at hhi
  rw [Nat.mul_add,Nat.mul_sub,Nat.mul_one]
  omega



/-- In the balanced no-loss profile at thirteen, eleven single hits are impossible. -/
theorem balanced_thirteen_no_loss (c b : ℕ) (hb : b ≤ 4) (hc : 11 ≤ c)
    (hcap : c ≤ 16) (hcost : 4*c ≤ 3*(16-c+1)+6*b) : False := by
  omega

/-- In the balanced profile with a lost endpoint, ten single hits are impossible. -/
theorem balanced_thirteen_with_loss (c b : ℕ) (hb : b ≤ 3) (hc : 10 ≤ c)
    (hcap : c ≤ 16) (hcost : 4*c ≤ 3*(16-c+1)+6*b) : False := by
  omega

#print axioms full_difference_fiber_unique
#print axioms opposite_corners_balanced
#print axioms balanced_thirteen_no_loss
#print axioms balanced_thirteen_with_loss

end Erdos650Balanced

/- Closed 3N inventory for the four-block Hall argument.
   Arithmetic/counting donor: Svyable/unsolved-math-lab PR130,
   commit 2b6d02a1108ce898a26bfc9c0df38b37adc6b898, HalfCut.lean.
   The opposite-corner proof is retained. Its application is transported
   afresh to a right-closed three-block prefix; no theorem status is imported.
   Build status: candidate until this file passes its own pinned replay. -/
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option warningAsError true
set_option maxHeartbeats 6000000

namespace Erdos650ClosedTriple

private def lastMultiple (k a : ℕ) : ℕ := k - k % a

private lemma lastMultiple_dvd (k a : ℕ) : a ∣ lastMultiple k a := by
  refine ⟨k/a, ?_⟩
  have h := Nat.mod_add_div k a
  unfold lastMultiple
  omega

private lemma lastMultiple_bounds (k a : ℕ) (ha : 0 < a) :
    lastMultiple k a ≤ k ∧ k < lastMultiple k a + a := by
  have h := Nat.mod_lt k ha
  have h' := Nat.mod_le k a
  unfold lastMultiple
  omega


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
theorem opposite_corners {α : Type} [DecidableEq α] (S : Finset α)
    (L R B : Finset ℕ) (u v z : α → ℕ)
    (hu : ∀ a ∈ S, u a ∈ L) (hz : ∀ a ∈ S, z a ∈ R)
    (hv : ∀ a ∈ S, v a ∈ B) (he : ∀ a ∈ S, u a + z a = 2*v a)
    (hlt : ∀ x ∈ L, ∀ y ∈ R, x < y)
    (hi : Set.InjOn (fun a => z a - u a) (S : Set α)) :
    4*S.card ≤ min L.card R.card * (L.card*R.card-S.card) + 6*B.card := by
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
  have hhi := high_clashes H d _ _ hd cap
  have hsize : H.card = L.card * R.card := by unfold H; rw [card_product]
  rw [hsize] at hhi
  rw [Nat.mul_sub]
  omega


private theorem next_gap {a b c : ℕ} (hb : a ∣ b) (hc : a ∣ c) (hlt : b < c) :
    b+a ≤ c := by
  have := Nat.le_of_dvd (show 0 < c-b by omega) (Nat.dvd_sub hc hb)
  omega


/-- Inventory in a right-closed three-block prefix.  The larger ambient
carrier G may contain later marks; R explicitly stops at the third cut. -/
theorem closed_triple_inventory (S G : Finset ℕ) (N k : ℕ)
    (hs : ∀ a ∈ S, 1 ≤ a ∧ a ≤ N)
    (hG : ∀ a ∈ S, ∀ b : ℕ, k < b → b ≤ k+3*N → a ∣ b → b ∈ G) :
    let L := G.filter (fun b => b ≤ k+N)
    let M := G.filter (fun b => k+N < b ∧ b ≤ k+2*N)
    let R := G.filter (fun b => k+2*N < b ∧ b ≤ k+3*N)
    ∃ i j c : ℕ, i+j = M.card ∧ c ≤ L.card*R.card ∧
      2*S.card ≤ L.card*i+j*R.card+c ∧
      S.card ≤ L.card*i+c ∧ S.card ≤ j*R.card+c ∧
      4*c ≤ min L.card R.card * (L.card*R.card-c)+6*M.card := by
  classical
  let L := G.filter (fun b => b ≤ k+N)
  let M := G.filter (fun b => k+N < b ∧ b ≤ k+2*N)
  let R := G.filter (fun b => k+2*N < b ∧ b ≤ k+3*N)
  change ∃ i j c : ℕ, i+j = M.card ∧ c ≤ L.card*R.card ∧
    2*S.card ≤ L.card*i+j*R.card+c ∧
    S.card ≤ L.card*i+c ∧ S.card ≤ j*R.card+c ∧
    4*c ≤ min L.card R.card * (L.card*R.card-c)+6*M.card
  let pair (c a : ℕ) : ℕ × ℕ :=
    (lastMultiple c a, lastMultiple c a+a)
  have pairinj (c : ℕ) : Function.Injective (pair c) := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [pair] at h1 h2
    omega
  have hpair : ∀ a ∈ S, pair (k+N) a ∈ L ×ˢ M := by
    intro a has
    obtain ⟨ha0,han⟩ := hs a has
    obtain ⟨hl,hr⟩ := lastMultiple_bounds (k+N) a ha0
    have hd := lastMultiple_dvd (k+N) a
    rw [Finset.mem_product]
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr
      ⟨hG a has _ (by omega) (by omega) hd,hl⟩,
      Finset.mem_filter.mpr
      ⟨hG a has _ (by omega) (by omega) (dvd_add hd (dvd_refl _)),hr,by omega⟩⟩
  let u (a : ℕ) := lastMultiple (k+N) a
  let v (a : ℕ) := u a+a
  let w (a : ℕ) := lastMultiple (k+2*N) a
  let z (a : ℕ) := w a+a
  have v_eq (a : ℕ) : v a = u a+a := rfl
  have z_eq (a : ℕ) : z a = w a+a := rfl
  have ub (a : ℕ) (has : a ∈ S) : u a ≤ k+N ∧ k+N < v a :=
    lastMultiple_bounds (k+N) a (hs a has).1
  have wb (a : ℕ) (has : a ∈ S) : w a ≤ k+2*N ∧ k+2*N < z a :=
    lastMultiple_bounds (k+2*N) a (hs a has).1
  have wd (a : ℕ) : a ∣ w a := lastMultiple_dvd _ _
  have leftPair (a : ℕ) (has : a ∈ S) : u a ∈ L ∧ v a ∈ M :=
    Finset.mem_product.mp (hpair a has)
  have rightPair (a : ℕ) (has : a ∈ S) : w a ∈ M ∧ z a ∈ R := by
    have hna := hs a has
    have hw := wb a has
    have hza := z_eq a
    exact ⟨Finset.mem_filter.mpr
      ⟨hG a has _ (by omega) (by omega) (wd a),by omega,hw.1⟩,
      Finset.mem_filter.mpr
      ⟨hG a has _ (by omega) (by omega) (dvd_add (wd a) (dvd_refl _)),
        hw.2,by omega⟩⟩
  let Lo := M.filter (fun y => 2*y ≤ 2*k+3*N)
  let Hi := M.filter (fun y => ¬ 2*y ≤ 2*k+3*N)
  have hsplit : Lo.card+Hi.card = M.card :=
    Finset.card_filter_add_card_filter_not (s := M)
      (p := fun y => 2*y ≤ 2*k+3*N)
  let P := S.filter (fun a => 2*v a ≤ 2*k+3*N)
  let Q := S.filter (fun a => ¬ 2*w a ≤ 2*k+3*N)
  let C := S.filter (fun a => v a = w a)
  have hp : P.card ≤ L.card*Lo.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+N)) ?_ (pairinj _).injOn
    intro a haP
    obtain ⟨has,hh⟩ := Finset.mem_filter.mp haP
    have hh' := leftPair a has
    exact Finset.mem_product.mpr
      ⟨hh'.1,Finset.mem_filter.mpr ⟨hh'.2,hh⟩⟩
  have hq : Q.card ≤ Hi.card*R.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+2*N)) ?_ (pairinj _).injOn
    intro a haQ
    obtain ⟨has,hh⟩ := Finset.mem_filter.mp haQ
    have hh' := rightPair a has
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hh'.1,hh⟩,hh'.2⟩
  have hc : C.card ≤ L.card*R.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun a => (u a,z a)) ?_ ?_
    · intro a haC
      have has := (Finset.mem_filter.mp haC).1
      exact Finset.mem_product.mpr
        ⟨(leftPair a has).1,(rightPair a has).2⟩
    · intro a haC b hbC eq
      have h1 := (Finset.mem_filter.mp haC).2
      have h2 := (Finset.mem_filter.mp hbC).2
      have hu : u a = u b := congrArg Prod.fst eq
      have hz : z a = z b := congrArg Prod.snd eq
      have h3 := v_eq a
      have h4 := z_eq a
      have h5 := v_eq b
      have h6 := z_eq b
      omega
  have cover (a : ℕ) (has : a ∈ S) :
      (a ∈ P ∧ a ∈ Q) ∨ (a ∈ C ∧ (a ∈ P ∨ a ∈ Q)) := by
    have hu := ub a has
    have hw := wb a has
    have hv := v_eq a
    have hz := z_eq a
    have hd : a ∣ v a :=
      dvd_add (lastMultiple_dvd (k+N) a) (dvd_refl _)
    rcases lt_trichotomy (v a) (w a) with h|h|h
    · have hgap := next_gap hd (wd a) h
      exact Or.inl ⟨Finset.mem_filter.mpr ⟨has,by omega⟩,
        Finset.mem_filter.mpr ⟨has,by omega⟩⟩
    · refine Or.inr ⟨Finset.mem_filter.mpr ⟨has,h⟩,?_⟩
      by_cases hlow : 2*v a ≤ 2*k+3*N
      · exact Or.inl (Finset.mem_filter.mpr ⟨has,hlow⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨has,by omega⟩)
    · have hgap := next_gap (wd a) hd h
      have hn := hs a has
      omega
  have sub₁ : S ⊆ P ∪ Q := by
    intro a h
    exact Finset.mem_union.mpr
      ((cover a h).elim (fun g => Or.inl g.1) And.right)
  have sub₂ : S ⊆ (P ∩ Q) ∪ C := by
    intro a h
    exact Finset.mem_union.mpr ((cover a h).elim
      (fun g => Or.inl (Finset.mem_inter.mpr g)) (fun g => Or.inr g.1))
  have sub₃ : S ⊆ Q ∪ C := by
    intro a h
    exact Finset.mem_union.mpr
      ((cover a h).elim (fun g => Or.inl g.2) (fun g => Or.inr g.1))
  have sub₄ : S ⊆ P ∪ C := by
    intro a h
    exact Finset.mem_union.mpr
      ((cover a h).elim (fun g => Or.inl g.1) (fun g => Or.inr g.1))
  have b₁ := Finset.card_le_card sub₁
  have b₂ := (Finset.card_le_card sub₂).trans (Finset.card_union_le _ _)
  have b₃ := (Finset.card_le_card sub₃).trans (Finset.card_union_le _ _)
  have b₄ := (Finset.card_le_card sub₄).trans (Finset.card_union_le _ _)
  have ident := Finset.card_union_add_card_inter P Q
  have heqC (a : ℕ) (haC : a ∈ C) : z a = u a+2*a := by
    have hh := (Finset.mem_filter.mp haC).2
    have hv := v_eq a
    have hz := z_eq a
    omega
  have energy : 4*C.card ≤
      min L.card R.card * (L.card*R.card-C.card)+6*M.card := by
    refine opposite_corners C L R M u v z ?_ ?_ ?_ ?_ ?_ ?_
    · intro a haC
      exact (leftPair a (Finset.mem_filter.mp haC).1).1
    · intro a haC
      exact (rightPair a (Finset.mem_filter.mp haC).1).2
    · intro a haC
      exact (leftPair a (Finset.mem_filter.mp haC).1).2
    · intro a haC
      have hv := v_eq a
      have hz := heqC a haC
      omega
    · intro x hx y hy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      omega
    · intro a haC b hbC eq
      change z a-u a = z b-u b at eq
      have h1 := heqC a haC
      have h2 := heqC b hbC
      omega
  exact ⟨Lo.card,Hi.card,C.card,hsplit,hc,by omega,by omega,by omega,energy⟩

private theorem pair_sum_nine (a b : ℕ) (hprod : 18 ≤ a*b) :
    9 ≤ a+b := by
  by_contra! h
  have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by
    omega
  rcases ha with h|h|h|h|h|h|h|h|h <;> subst a <;> omega

/-- The complete deficient four-block list at nineteen from adjacent cuts alone. -/
theorem nineteen_profiles (a b c d : ℕ)
    (hsize : a+b+c+d < 19)
    (h1 : 19 ≤ a*b) (h2 : 19 ≤ b*c) (h3 : 18 ≤ c*d) :
    (a=4 ∧ b=5 ∧ c=4 ∧ d=5) ∨
    (a=4 ∧ b=5 ∧ c=5 ∧ d=4) ∨
    (a=4 ∧ b=5 ∧ c=6 ∧ d=3) ∨
    (a=5 ∧ b=4 ∧ c=5 ∧ d=4) ∨
    (a=5 ∧ b=4 ∧ c=6 ∧ d=3) := by
  have hab := pair_sum_nine a b (by omega)
  have hcd := pair_sum_nine c d h3
  have hab9 : a+b=9 := by omega
  have hcd9 : c+d=9 := by omega
  have ha : a=4 ∨ a=5 := by
    have hh : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by
      omega
    rcases hh with h|h|h|h|h|h|h|h|h|h <;> subst a <;> omega
  have hc : c=3 ∨ c=4 ∨ c=5 ∨ c=6 := by
    have hh : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 := by
      omega
    rcases hh with h|h|h|h|h|h|h|h|h|h <;> subst c <;> omega
  rcases ha with h|h <;> subst a <;>
    rcases hc with h|h|h|h <;> subst c <;> omega

/-- A lost final stride would overfill the first cut shifted one unit left. -/
theorem nineteen_no_loss (a b c d : ℕ)
    (hsize : a+b+c+d < 19)
    (h1 : 19 ≤ a*b) (h2 : 19 ≤ b*c) (h3 : 18 ≤ c*d)
    (hshift : 18 ≤ (a-1)*b) : False := by
  rcases nineteen_profiles a b c d hsize h1 h2 h3 with
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> omega

/-- Nineteen is beyond the adjacent-cut threshold: the midpoint collision
budget in the first three blocks eliminates every remaining profile. -/
theorem nineteen_profile_impossible (a b c d i j e : ℕ)
    (hsize : a+b+c+d < 19)
    (h1 : 19 ≤ a*b) (h2 : 19 ≤ b*c) (h3 : 19 ≤ c*d)
    (hsplit : i+j=b) (he : e ≤ a*c)
    (hdouble : 38 ≤ a*i+j*c+e)
    (hleft : 19 ≤ a*i+e) (hright : 19 ≤ j*c+e)
    (hcost : 4*e ≤ min a c * (a*c-e)+6*b) : False := by
  rcases nineteen_profiles a b c d hsize h1 h2 (by omega) with
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    norm_num at hcost <;> omega


/-- Adapter for four-block Hall transport with the deficiency bound normalized. -/
theorem nineteen_shifted_impossible (a b c d : ℕ)
    (h1 : 19 ≤ a*b) (h2 : 19 ≤ b*c) (h3 : 18 ≤ c*d)
    (hg : a+b+c+d ≤ 18) (hshift : 18 ≤ (a-1)*b) : False := by
  exact nineteen_no_loss a b c d (by omega) h1 h2 h3 hshift

/-- Adapter exposing the midpoint witnesses to the final four-block transport. -/
theorem nineteen_closed_impossible (a b c d : ℕ)
    (h1 : 19 ≤ a*b) (h2 : 19 ≤ b*c) (h3 : 19 ≤ c*d)
    (hg : a+b+c+d ≤ 18)
    (i j e : ℕ) (hij : i+j=b) (he : e ≤ a*c)
    (hcover : 38 ≤ a*i+j*c+e)
    (hleft : 19 ≤ a*i+e) (hright : 19 ≤ j*c+e)
    (hcorners : 4*e ≤ min a c * (a*c-e)+6*b) : False := by
  exact nineteen_profile_impossible a b c d i j e (by omega)
    h1 h2 h3 hij he hcover hleft hright hcorners

/-- The first three-block midpoint relaxation is still feasible at twenty.
This is a count profile, not an arithmetic counterexample. -/
theorem twenty_inventory_wall :
    ∃ a b c d i j e : ℕ,
      a+b+c+d < 20 ∧ 20 ≤ a*b ∧ 20 ≤ b*c ∧ 20 ≤ c*d ∧
      i+j=b ∧ e ≤ a*c ∧ 40 ≤ a*i+j*c+e ∧
      20 ≤ a*i+e ∧ 20 ≤ j*c+e ∧
      4*e ≤ min a c * (a*c-e)+6*b := by
  exact ⟨4,5,6,4,2,3,14,by decide⟩

#print axioms opposite_corners
#print axioms closed_triple_inventory
#print axioms nineteen_profiles
#print axioms nineteen_no_loss
#print axioms nineteen_profile_impossible
#print axioms nineteen_shifted_impossible
#print axioms nineteen_closed_impossible
#print axioms twenty_inventory_wall

end Erdos650ClosedTriple

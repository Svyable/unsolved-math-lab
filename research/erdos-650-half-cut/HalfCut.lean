/- Open 3N matching. Hall setup and real transport adapted from Lab #112,
   4288a1ec49e6ca42aa753f5406b81325152a27ac. The middle split,
   outer-pair injection and shifted loss estimate are used together. -/
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option warningAsError true
set_option maxHeartbeats 6000000

namespace Erdos650HalfCut

def HasMatching (A : Finset ℕ) (x L : ℝ) (r : ℕ) : Prop :=
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧ (∀ i, x < (b i : ℝ) ∧ (b i : ℝ) < x + L) ∧
    (∀ i, a i ∣ b i)

noncomputable def fScale (c : ℝ) (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (c * (N : ℝ)) r}

private def baseMultiple (k a : ℕ) : ℕ := k - k % a

private lemma baseMultiple_dvd (k a : ℕ) : a ∣ baseMultiple k a := by
  refine ⟨k/a, ?_⟩
  have h := Nat.mod_add_div k a
  unfold baseMultiple
  omega

private lemma baseMultiple_bounds (k a : ℕ) (ha : 0 < a) :
    baseMultiple k a ≤ k ∧ k < baseMultiple k a + a := by
  have h := Nat.mod_lt k ha
  have h' := Nat.mod_le k a
  unfold baseMultiple
  omega


/-- The greatest hit of the class `a ∣ b + phase a` at or below `k`.
The calls below are at cuts at least as large as the stride, so subtraction
cannot truncate the hit even when the phase exceeds the cut. -/
private def lastMultiple (phase : ℕ → ℕ) (k a : ℕ) : ℕ :=
  baseMultiple (k + phase a) a - phase a

private lemma lastMultiple_dvd (phase : ℕ → ℕ) (k a : ℕ)
    (ha : 0 < a) (hk : a ≤ k) : a ∣ lastMultiple phase k a + phase a := by
  have hb := baseMultiple_bounds (k + phase a) a ha
  have hd := baseMultiple_dvd (k + phase a) a
  have he : lastMultiple phase k a + phase a = baseMultiple (k + phase a) a := by
    unfold lastMultiple
    omega
  rw [he]
  exact hd

private lemma lastMultiple_bounds (phase : ℕ → ℕ) (k a : ℕ)
    (ha : 0 < a) (hk : a ≤ k) :
    lastMultiple phase k a ≤ k ∧ k < lastMultiple phase k a + a := by
  have hb := baseMultiple_bounds (k + phase a) a ha
  unfold lastMultiple
  omega

private lemma phase_add {a b r : ℕ} (h : a ∣ b + r) : a ∣ b + a + r := by
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    dvd_add h (dvd_refl a)

/-- The three capacities on the same subset rule out every small Hall failure. -/
theorem profile (s t l m r i j : ℕ)
    (hs : s ≤ 11) (hd : l + m + r < s)
    (hl : s ≤ l*m) (hr : t ≤ m*r) (hdiff : s ≤ t+1)
    (hshift : s = t ∨ t ≤ (l-1)*m)
    (hsplit : i+j = m)
    (hdouble : 2*t ≤ l*i + j*r + l*r)
    (hcover : t ≤ j*r + l*r) : False := by
  have hp : (s=10 ∧ l=2 ∧ m=5 ∧ r=2) ∨
      (s=11 ∧ l=2 ∧ m=6 ∧ r=2) ∨
      (s=11 ∧ l=3 ∧ m=4 ∧ r=3) ∨
      (s=11 ∧ l=3 ∧ m=5 ∧ r=2) := by
    have hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨
        m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 := by omega
    clear hsplit hdouble hcover hshift
    rcases hm with h|h|h|h|h|h|h|h|h|h|h <;> subst m <;> omega
  rcases hp with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> omega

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


/-- The extra input at twelve is an upper bound on repeated differences
of the outer grid, charged against equal midpoints of single-hit rows. -/
theorem twelve_profile (s t l m r i j c b : ℕ)
    (hs : s ≤ 12) (hd : l+m+r < s)
    (hl : s ≤ l*m) (hr : t ≤ m*r) (hdiff : s ≤ t+1)
    (hshift : s = t ∨ (t ≤ (l-1)*m ∧ b+1 = m))
    (hsplit : i+j = m) (hb : b ≤ m)
    (hc : c ≤ l*r)
    (hdouble : 2*t ≤ l*i+j*r+c)
    (hp : t ≤ l*i+c) (hq : t ≤ j*r+c)
    (hcost : 4*c ≤ min l r * (l*r-c) + 6*b) : False := by
  by_cases h : s ≤ 11
  · exact profile s t l m r i j h hd hl hr hdiff
      (hshift.imp_right And.left) hsplit (by omega) (by omega)
  have hs12 : s = 12 := by omega
  subst s
  have hp' : (l=2 ∧ m=6 ∧ r=2) ∨ (l=2 ∧ m=6 ∧ r=3) ∨
      (l=2 ∧ m=7 ∧ r=2) ∨ (l=3 ∧ m=4 ∧ r=3) ∨ (l=3 ∧ m=4 ∧ r=4) ∨
      (l=3 ∧ m=5 ∧ r=3) ∨ (l=3 ∧ m=6 ∧ r=2) ∨ (l=4 ∧ m=3 ∧ r=4) ∨
      (l=4 ∧ m=4 ∧ r=3) := by
    have hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨
        m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 ∨ m=11 := by omega
    clear hsplit hdouble hcost hc hb hp hq hshift
    rcases hm with h|h|h|h|h|h|h|h|h|h|h|h <;> subst m <;> omega
  rcases hp' with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    norm_num at hcost <;> omega

private theorem next_gap {a b c : ℕ} (hb : a ∣ b) (hc : a ∣ c) (hlt : b < c) :
    b+a ≤ c := by
  have := Nat.le_of_dvd (show 0 < c-b by omega) (Nat.dvd_sub hc hb)
  omega

private theorem integer_matching (phase : ℕ → ℕ) (A : Finset ℕ) (N k : ℕ) (hA : A.card ≤ 12)
    (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    ∃ f : (↑A : Set ℕ) → ℕ, Function.Injective f ∧
      ∀ a, k < f a ∧ f a < k+3*N ∧ a.val ∣ f a + phase a.val := by
  classical
  let t (a : (↑A : Set ℕ)) : Finset ℕ := (Finset.Ioo k (k+3*N)).filter (fun b => a.val ∣ b + phase a.val)
  suffices hm : ∀ s : Finset (↑A : Set ℕ), s.card ≤ (s.biUnion t).card by
    obtain ⟨f, hi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hm
    refine ⟨f, hi, fun a => ?_⟩
    have h := hf a
    simpa [t, and_assoc] using h
  intro s
  let G := s.biUnion t
  let L := G.filter (fun b => b ≤ k+N)
  let M := G.filter (fun b => k+N < b ∧ b ≤ k+2*N)
  let R := G.filter (fun b => k+2*N < b)
  have hLM : Disjoint L M := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [L, M, Finset.mem_filter] at hb hc
    omega
  have hMR : Disjoint (L ∪ M) R := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [Finset.mem_union, L, M, R, Finset.mem_filter] at hb hc
    rcases hb with h | h <;> omega
  have heq : L ∪ M ∪ R = G := by
    ext b
    by_cases hb : b ∈ G
    · (simp [L, M, R, hb]; omega)
    · simp [L, M, R, hb]
  have hG : L.card + M.card + R.card = G.card := by
    rw [← Finset.card_union_of_disjoint hLM, ← Finset.card_union_of_disjoint hMR, heq]
  have hN (a : (↑A : Set ℕ)) : 1 ≤ a.val ∧ a.val ≤ N := ha a.val a.property
  have memG {a : (↑A : Set ℕ)} {b : ℕ} (hs : a ∈ s) (hb : k < b)
      (hb' : b < k+3*N) (hd : a.val ∣ b + phase a.val) : b ∈ G := by
    exact Finset.mem_biUnion.mpr ⟨a, hs, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb,hb'⟩,hd⟩⟩
  let pair (c : ℕ) (a : (↑A : Set ℕ)) : ℕ × ℕ :=
    (lastMultiple phase c a.val, lastMultiple phase c a.val + a.val)
  have pairinj (c : ℕ) : Function.Injective (pair c) := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [pair] at h1 h2
    apply Subtype.ext
    omega
  have hpair : ∀ a ∈ s, pair (k+N) a ∈ L ×ˢ M := by
    intro a hsa
    change a ∈ s at hsa
    have ⟨ha0, han⟩ := hN a
    have ⟨hl, hr⟩ := lastMultiple_bounds phase (k+N) a.val (by omega) (by omega)
    have hd := lastMultiple_dvd phase (k+N) a.val (by omega) (by omega)
    change pair (k+N) a ∈ L ×ˢ M
    rw [Finset.mem_product]
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega) hd, hl⟩,
      Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega) (phase_add hd),
         hr, by omega⟩⟩
  have h₁ : s.card ≤ L.card*M.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card_of_injOn (pair (k+N)) hpair (pairinj _).injOn
  let u (a : (↑A : Set ℕ)) := lastMultiple phase (k+N) a.val
  let v (a : (↑A : Set ℕ)) := u a + a.val
  let w (a : (↑A : Set ℕ)) := lastMultiple phase (k+2*N) a.val
  let z (a : (↑A : Set ℕ)) := w a + a.val
  let T := s.filter (fun a => z a < k+3*N)
  have v_eq (a : (↑A : Set ℕ)) : v a = u a + a.val := rfl
  have z_eq (a : (↑A : Set ℕ)) : z a = w a + a.val := rfl
  have ub (a : (↑A : Set ℕ)) : u a ≤ k+N ∧ k+N < v a :=
    lastMultiple_bounds phase (k+N) a.val (hN a).1 (by have := (hN a).2; omega)
  have wb (a : (↑A : Set ℕ)) : w a ≤ k+2*N ∧ k+2*N < z a :=
    lastMultiple_bounds phase (k+2*N) a.val (hN a).1 (by have := (hN a).2; omega)
  have wd (a : (↑A : Set ℕ)) : a.val ∣ w a + phase a.val :=
    lastMultiple_dvd phase _ _ (hN a).1 (by have := (hN a).2; omega)
  have leftPair (a : (↑A : Set ℕ)) (haT : a ∈ T) : u a ∈ L ∧ v a ∈ M :=
    Finset.mem_product.mp (hpair a (Finset.mem_filter.mp haT).1)
  have rightPair (a : (↑A : Set ℕ)) (haT : a ∈ T) : w a ∈ M ∧ z a ∈ R := by
    obtain ⟨has,hz⟩ := Finset.mem_filter.mp haT
    have hna := hN a
    have hw := wb a
    have hza := z_eq a
    exact ⟨Finset.mem_filter.mpr ⟨memG has (by omega) (by omega) (wd a), by omega, hw.1⟩,
      Finset.mem_filter.mpr ⟨memG has (by omega) hz (phase_add (wd a)),hw.2⟩⟩
  have h₂ : T.card ≤ M.card*R.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+2*N)) ?_ (pairinj _).injOn
    intro a haT
    exact Finset.mem_product.mpr (rightPair a haT)
  -- A missing right crossing forces both boundary marks. Move the first
  -- cut left by one integer, replacing the last middle mark by the first boundary.
  have loss : s.card ≤ T.card+1 ∧
      (s.card = T.card ∨ (T.card ≤ (L.card-1)*M.card ∧ (M.erase (k+2*N)).card + 1 = M.card)) := by
    by_cases h : ∃ a ∈ s, k+3*N ≤ z a
    · obtain ⟨a,has,hza⟩ := h
      have hwa := wb a
      have hna := hN a
      have hzz := z_eq a
      have haN : a.val = N := by omega
      have hw2 : w a = k+2*N := by omega
      have hd2 : a.val ∣ k+2*N + phase a.val := by rw [← hw2]; exact wd a
      have hd1 : a.val ∣ k+N + phase a.val := by
        rw [show k+N + phase a.val = k+2*N + phase a.val - a.val by omega]
        exact Nat.dvd_sub hd2 (dvd_refl _)
      have hL : k+N ∈ L := Finset.mem_filter.mpr
        ⟨memG has (by omega) (by omega) hd1, le_rfl⟩
      have hM : k+2*N ∈ M := Finset.mem_filter.mpr
        ⟨memG has (by omega) (by omega) hd2, by omega, le_rfl⟩
      have he : T = s.erase a := by
        ext b
        simp only [T, Finset.mem_erase, Finset.mem_filter]
        have hnb := hN b
        have hwb := wb b
        have hzb := z_eq b
        constructor
        · rintro ⟨hb,hlt⟩
          exact ⟨fun eq => by subst b; omega,hb⟩
        · rintro ⟨hne,hb⟩
          have hval : b.val ≠ a.val := fun heq => hne (Subtype.ext heq)
          exact ⟨hb,by omega⟩
      have hsize : T.card + 1 = s.card := by rw [he,Finset.card_erase_add_one has]
      refine ⟨hsize.ge,Or.inr ⟨?_, Finset.card_erase_add_one hM⟩⟩
      let L' := L.erase (k+N)
      let M' := insert (k+N) (M.erase (k+2*N))
      have hL' : L'.card = L.card-1 := Finset.card_erase_of_mem hL
      have hM' : M'.card ≤ M.card := by
        exact (Finset.card_insert_le _ _).trans (Finset.card_erase_add_one hM).le
      have hbound : T.card ≤ L'.card*M'.card := by
        rw [← Finset.card_product]
        refine Finset.card_le_card_of_injOn (pair (k+N-1)) ?_ (pairinj _).injOn
        intro b hb
        have hbs := (Finset.mem_filter.mp (show b ∈ T from hb)).1
        have hb' : b ∈ s.erase a := by rw [← he]; exact hb
        have hne := (Finset.mem_erase.mp hb').1
        have hval : b.val ≠ a.val := fun heq => hne (Subtype.ext heq)
        have hnb := hN b
        have hbd := lastMultiple_bounds phase (k+N-1) b.val hnb.1 (by omega)
        have hdd := lastMultiple_dvd phase (k+N-1) b.val hnb.1 (by omega)
        change pair (k+N-1) b ∈ L' ×ˢ M'
        rw [Finset.mem_product]
        dsimp only [pair]
        refine ⟨Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
          ⟨memG hbs (by omega) (by omega) hdd, by omega⟩⟩, ?_⟩
        apply Finset.mem_insert.mpr
        by_cases eq : lastMultiple phase (k+N-1) b.val + b.val = k+N
        · exact Or.inl eq
        · exact Or.inr (Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr
            ⟨memG hbs (by omega) (by omega) (phase_add hdd),by omega,by omega⟩⟩)
      rw [hL'] at hbound
      exact hbound.trans (Nat.mul_le_mul_left _ hM')
    · have he : T = s := by
        ext b
        simp only [T, Finset.mem_filter]
        exact ⟨And.left,fun hb => ⟨hb, lt_of_not_ge (fun hge => h ⟨b,hb,hge⟩)⟩⟩
      rw [he]
      exact ⟨by omega,Or.inl rfl⟩
  -- Multiple middle hits straddle the midpoint. Single hits give an outer
  -- pair whose gap is twice the stride, so no two such strides reuse it.
  let Lo := M.filter (fun y => 2*y ≤ 2*k+3*N)
  let Hi := M.filter (fun y => ¬ 2*y ≤ 2*k+3*N)
  have hsplit : Lo.card + Hi.card = M.card :=
    Finset.card_filter_add_card_filter_not (s := M) (p := fun y => 2*y ≤ 2*k+3*N)
  let P := T.filter (fun a => 2*v a ≤ 2*k+3*N)
  let Q := T.filter (fun a => ¬ 2*w a ≤ 2*k+3*N)
  let C := T.filter (fun a => v a = w a)
  have hp : P.card ≤ L.card*Lo.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+N)) ?_ (pairinj _).injOn
    intro a haP
    obtain ⟨ht,hh⟩ := Finset.mem_filter.mp haP
    have hh' := leftPair a ht
    exact Finset.mem_product.mpr ⟨hh'.1, Finset.mem_filter.mpr ⟨hh'.2,hh⟩⟩
  have hq : Q.card ≤ Hi.card*R.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+2*N)) ?_ (pairinj _).injOn
    intro a haQ
    obtain ⟨ht,hh⟩ := Finset.mem_filter.mp haQ
    have hh' := rightPair a ht
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hh'.1,hh⟩,hh'.2⟩
  have hc : C.card ≤ L.card*R.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun a => (u a,z a)) ?_ ?_
    · intro a haC
      have ht := (Finset.mem_filter.mp haC).1
      exact Finset.mem_product.mpr ⟨(leftPair a ht).1, (rightPair a ht).2⟩
    · intro a haC b hbC eq
      have h1 := (Finset.mem_filter.mp haC).2
      have h2 := (Finset.mem_filter.mp hbC).2
      have hu : u a = u b := congrArg Prod.fst eq
      have hz : z a = z b := congrArg Prod.snd eq
      have h3 := v_eq a
      have h4 := z_eq a
      have h5 := v_eq b
      have h6 := z_eq b
      apply Subtype.ext
      omega
  have cover (a : (↑A : Set ℕ)) (haT : a ∈ T) :
      (a ∈ P ∧ a ∈ Q) ∨ (a ∈ C ∧ (a ∈ P ∨ a ∈ Q)) := by
    have hu := ub a
    have hw := wb a
    have hv := v_eq a
    have hz := z_eq a
    have hd : a.val ∣ v a + phase a.val :=
      phase_add (lastMultiple_dvd phase (k+N) a.val (hN a).1 (by have := (hN a).2; omega))
    rcases lt_trichotomy (v a) (w a) with h|h|h
    · have hgap := next_gap hd (wd a) (show v a + phase a.val < w a + phase a.val by omega)
      exact Or.inl ⟨Finset.mem_filter.mpr ⟨haT,by omega⟩,
        Finset.mem_filter.mpr ⟨haT,by omega⟩⟩
    · refine Or.inr ⟨Finset.mem_filter.mpr ⟨haT,h⟩,?_⟩
      by_cases hlow : 2*v a ≤ 2*k+3*N
      · exact Or.inl (Finset.mem_filter.mpr ⟨haT,hlow⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨haT,by omega⟩)
    · have hgap := next_gap (wd a) hd (show w a + phase a.val < v a + phase a.val by omega)
      have hn := hN a
      omega
  have sub₁ : T ⊆ P ∪ Q := by
    intro a h
    exact Finset.mem_union.mpr ((cover a h).elim (fun g => Or.inl g.1) And.right)
  have sub₂ : T ⊆ (P ∩ Q) ∪ C := by
    intro a h
    exact Finset.mem_union.mpr ((cover a h).elim
      (fun g => Or.inl (Finset.mem_inter.mpr g)) (fun g => Or.inr g.1))
  have sub₃ : T ⊆ Q ∪ C := by
    intro a h
    exact Finset.mem_union.mpr ((cover a h).elim (fun g => Or.inl g.2) (fun g => Or.inr g.1))
  have b₁ := Finset.card_le_card sub₁
  have b₂ := (Finset.card_le_card sub₂).trans (Finset.card_union_le _ _)
  have b₃ := (Finset.card_le_card sub₃).trans (Finset.card_union_le _ _)
  have ident := Finset.card_union_add_card_inter P Q
  have hcard : s.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun a _ => a.property) ?_
    exact Subtype.val_injective.injOn
  by_contra! hbad
  change G.card < s.card at hbad
  have sub₄ : T ⊆ P ∪ C := by
    intro a h
    exact Finset.mem_union.mpr ((cover a h).elim (fun g => Or.inl g.1) (fun g => Or.inr g.1))
  have b₄ := (Finset.card_le_card sub₄).trans (Finset.card_union_le _ _)
  have heqC (a : (↑A : Set ℕ)) (haC : a ∈ C) : z a = u a + 2*a.val := by
    have hh := (Finset.mem_filter.mp haC).2
    have hv := v_eq a
    have hz := z_eq a
    omega
  have energy : 4*C.card ≤ min L.card R.card * (L.card * R.card - C.card) +
      6*(M.erase (k+2*N)).card := by
    refine opposite_corners C L R (M.erase (k+2*N)) u v z ?_ ?_ ?_ ?_ ?_ ?_
    · intro a haC
      exact (leftPair a (Finset.mem_filter.mp haC).1).1
    · intro a haC
      exact (rightPair a (Finset.mem_filter.mp haC).1).2
    · intro a haC
      have ht := (Finset.mem_filter.mp haC).1
      have hlt := (Finset.mem_filter.mp ht).2
      have hu := ub a
      have hv := v_eq a
      have hz := heqC a haC
      exact Finset.mem_erase.mpr ⟨by omega,(leftPair a ht).2⟩
    · intro a haC
      have hv := v_eq a
      have hz := heqC a haC
      omega
    · intro x hx y hy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      omega
    · intro a haC b hbC eq
      change z a - u a = z b - u b at eq
      have h1 := heqC a haC
      have h2 := heqC b hbC
      apply Subtype.ext
      omega
  have hrem : (M.erase (k+2*N)).card ≤ M.card :=
    Finset.card_le_card (Finset.erase_subset _ _)
  exact twelve_profile s.card T.card L.card M.card R.card Lo.card Hi.card C.card
    (M.erase (k+2*N)).card (hcard.trans hA) (by omega) h₁ h₂ loss.1 loss.2
    hsplit hrem hc (by omega) (by omega) (by omega) energy

/-- Independent phase classes: no simultaneous compatibility or common
translation of the residue assignments is assumed. -/
theorem phase_matching_le_twelve (phase : ℕ → ℕ)
    (N : ℕ) (A : Finset ℕ) (hA : A.card ≤ 12)
    (hb : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (x : ℝ) (hx : 1 ≤ x) :
    ∃ f : (↑A : Set ℕ) → ℕ, Function.Injective f ∧
      ∀ a, x < (f a : ℝ) ∧ (f a : ℝ) < x + 3*(N : ℝ) ∧
        a.val ∣ f a + phase a.val := by
  classical
  let k := ⌊x⌋₊
  obtain ⟨f,hfi,hf⟩ := integer_matching phase A N k hA hb
  refine ⟨f,hfi,fun a => ?_⟩
  have hzero : 0 ≤ x := by linarith
  have hk : (k : ℝ) ≤ x := Nat.floor_le hzero
  have hlt : x < (k : ℝ)+1 := Nat.lt_floor_add_one x
  obtain ⟨hlo,hhi,hd⟩ := hf a
  refine ⟨?_,?_,hd⟩
  · have hh : ((k+1 : ℕ) : ℝ) ≤ (f a : ℝ) := by exact_mod_cast hlo
    push_cast at hh
    exact hlt.trans_le hh
  · have hh : (f a : ℝ) < ((k+3*N : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at hh
    linarith

/-- Prescribe a residue independently for every distinct stride.
The representative for a stride has exactly that residue modulo it. -/
theorem residue_matching_le_twelve (residue : ℕ → ℕ)
    (N : ℕ) (A : Finset ℕ) (hA : A.card ≤ 12)
    (hb : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (x : ℝ) (hx : 1 ≤ x) :
    ∃ f : (↑A : Set ℕ) → ℕ, Function.Injective f ∧
      ∀ a, x < (f a : ℝ) ∧ (f a : ℝ) < x + 3*(N : ℝ) ∧
        Nat.ModEq a.val (f a) (residue a.val) := by
  let phase (a : ℕ) := a - residue a % a
  obtain ⟨f,hi,hf⟩ := phase_matching_le_twelve phase N A hA hb x hx
  refine ⟨f,hi,fun a => ⟨(hf a).1,(hf a).2.1,?_⟩⟩
  have ha : 0 < a.val := (hb a.val a.property).1
  have hr := Nat.mod_lt (residue a.val) ha
  have he : residue a.val % a.val + phase a.val = a.val := by
    dsimp [phase]
    omega
  have hz : Nat.ModEq a.val (residue a.val % a.val + phase a.val) 0 := by
    rw [he]
    exact Nat.modulus_modEq_zero
  have hd : Nat.ModEq a.val (f a + phase a.val) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (hf a).2.2
  exact (Nat.ModEq.add_right_cancel' (phase a.val) (hd.trans hz.symm)).trans
    (Nat.mod_modEq (residue a.val) a.val)

/-- A very large phase does not truncate the selected predecessor. -/
theorem large_phase_control :
    lastMultiple (fun _ => 1000001) 20 10 = 19 ∧
    lastMultiple (fun _ => 1000001) 30 10 + 10 = 39 ∧
    lastMultiple (fun _ => 1000000) 30 10 + 10 = 40 := by
  unfold lastMultiple baseMultiple
  decide

/-- These two prescribed classes cannot be obtained from one common
translation of the zero classes. The matching theorem still covers them. -/
theorem incompatible_phases_control :
    ¬ ∃ q : ℕ, Nat.ModEq 2 q 0 ∧ Nat.ModEq 4 q 1 := by
  rintro ⟨q,h₂,h₄⟩
  have hmod := h₄.of_dvd (by decide : 2 ∣ 4)
  have he : Nat.ModEq 2 0 1 := h₂.symm.trans hmod
  change 0 % 2 = 1 % 2 at he
  norm_num at he

theorem fScale_three_of_le_twelve (m : ℕ) (hm : m ≤ 12) : fScale 3 m = m := by
  have hvalid : ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (3 * (N : ℝ)) m := by
    intro N A hA hb x hx
    classical
    let k := ⌊x⌋₊
    obtain ⟨f, hfi, hf⟩ := integer_matching (fun _ => 0) A N k (hA.le.trans hm) hb
    let e : Fin m ≃ (↑A : Set ℕ) :=
      (Fintype.equivFinOfCardEq (by simpa using hA)).symm
    refine ⟨fun i => (e i).val, f ∘ e, Subtype.val_injective.comp e.injective,
      hfi.comp e.injective, fun i => (e i).property, ?_, fun i => by simpa using (hf (e i)).2.2⟩
    intro i
    have hzero : 0 ≤ x := by linarith
    have hk : (k : ℝ) ≤ x := Nat.floor_le hzero
    have hlt : x < (k : ℝ)+1 := Nat.lt_floor_add_one x
    obtain ⟨hlo,hhi,_⟩ := hf (e i)
    change x < (f (e i) : ℝ) ∧ (f (e i) : ℝ) < x+3*(N:ℝ)
    constructor
    · have hh : ((k+1 : ℕ) : ℝ) ≤ (f (e i) : ℝ) := by exact_mod_cast hlo
      push_cast at hh
      exact hlt.trans_le hh
    · have hh : (f (e i) : ℝ) < ((k+3*N : ℕ) : ℝ) := by exact_mod_cast hhi
      push_cast at hh
      linarith
  have hupper (r : ℕ) (hr : ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (3 * (N : ℝ)) r) : r ≤ m := by
    let A : Finset ℕ := Finset.Icc 1 m
    have hA : A.card = m := by simp [A, Nat.card_Icc]
    obtain ⟨a,b,hai,hbi,ha,hb,hab⟩ :=
      hr m A hA (by intro a ha; exact Finset.mem_Icc.mp ha) 1 (by norm_num)
    have hi : Function.Injective (fun i => (⟨a i, ha i⟩ : (↑A : Set ℕ))) :=
      fun _ _ eq => hai (congrArg Subtype.val eq)
    have hc := Fintype.card_le_of_injective _ hi
    simpa [hA] using hc
  unfold fScale
  apply le_antisymm
  · exact csSup_le ⟨m,hvalid⟩ (fun r hr => hupper r hr)
  · exact le_csSup ⟨m,fun r hr => hupper r hr⟩ hvalid

theorem fScale_three_ten : fScale 3 10 = 10 := fScale_three_of_le_twelve 10 (by decide)
theorem fScale_three_eleven : fScale 3 11 = 11 := fScale_three_of_le_twelve 11 (by decide)
theorem fScale_three_twelve : fScale 3 12 = 12 := fScale_three_of_le_twelve 12 (by decide)

#print axioms phase_matching_le_twelve
#print axioms residue_matching_le_twelve
#print axioms large_phase_control
#print axioms incompatible_phases_control
#print axioms profile
#print axioms opposite_corners
#print axioms twelve_profile
#print axioms fScale_three_of_le_twelve
#print axioms fScale_three_ten
#print axioms fScale_three_eleven
#print axioms fScale_three_twelve

end Erdos650HalfCut

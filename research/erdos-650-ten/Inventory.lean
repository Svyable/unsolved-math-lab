import Target
import Mathlib.Data.Finset.Sum

/-!
# A global three-inventory bound in the open 3N window

The actual crossing-pair and midpoint-cover arguments below are adapted from
Lab PR #130, HalfCut.lean at 2b6d02a1108ce898a26bfc9c0df38b37adc6b898.
Only those arguments are reused, independently compiled here. The unrestricted
quadratic estimate, partial Hall construction and exact Good/f3 consequences
are the new steps. There is no restriction on the size of the stride set.
-/

set_option maxHeartbeats 6000000

namespace Erdos650Inventory

open Finset

/-- Two complementary inventory capacities have sharp coefficient nine. -/
theorem inventory_real (q u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hproduct : q ≤ v*w) (hcover : 2*q ≤ u*(v+w)) :
    9*q ≤ (u+v+w)^2 := by
  by_cases hcut : 2*u ≤ v+w
  · have hfirst : 0 ≤ v+w-2*u := by linarith
    have hsecond : 0 ≤ 2*(v+w)-u := by linarith
    have hmul := mul_nonneg hfirst hsecond
    nlinarith
  · have hfirst : 0 ≤ 2*u-(v+w) := by linarith
    have hsecond : 0 ≤ 2*u+5*(v+w) := by positivity
    have hmul := mul_nonneg hfirst hsecond
    nlinarith [sq_nonneg (v-w)]

/-- The two cuts and the midpoint inventory control every finite subset. -/
theorem inventory_nat (q l m r i j : ℕ)
    (hl : q ≤ l*m) (hr : q ≤ m*r) (hsplit : i+j=m)
    (hcover : 2*q ≤ l*i+j*r+l*r) :
    9*q ≤ (l+m+r)^2 := by
  rcases le_total l r with hle | hle
  · have hmul : l*i ≤ r*i := Nat.mul_le_mul_right i hle
    have hc : 2*q ≤ r*(l+m) := by rw [← hsplit]; nlinarith
    have h := inventory_real (q : ℝ) r l m
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast hl) (by exact_mod_cast hc)
    have h' : (9 : ℝ)*q ≤ ((l : ℝ)+m+r)^2 := by nlinarith
    exact_mod_cast h'
  · have hmul : j*r ≤ j*l := Nat.mul_le_mul_left j hle
    have hc : 2*q ≤ l*(m+r) := by rw [← hsplit]; nlinarith
    exact_mod_cast inventory_real (q : ℝ) l m r
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast hr) (by exact_mod_cast hc)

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


private theorem next_gap {a b c : ℕ} (hb : a ∣ b) (hc : a ∣ c) (hlt : b < c) :
    b+a ≤ c := by
  have := Nat.le_of_dvd (show 0 < c-b by omega) (Nat.dvd_sub hc hb)
  omega

/-- Every actual neighborhood obeys the global quadratic bound.
The subtraction is natural subtraction, so the statement includes the empty set. -/
theorem integer_neighborhood_bound (A : Finset ℕ) (N k : ℕ)
    (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (s : Finset (↑A : Set ℕ)) :
    9*(s.card-1) ≤
      (s.biUnion (fun a =>
        (Finset.Ioo k (k+3*N)).filter (fun b => a.val ∣ b))).card^2 := by
  classical
  let t (a : (↑A : Set ℕ)) : Finset ℕ :=
    (Finset.Ioo k (k+3*N)).filter (fun b => a.val ∣ b)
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
      (hb' : b < k+3*N) (hd : a.val ∣ b) : b ∈ G := by
    exact Finset.mem_biUnion.mpr ⟨a, hs, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb,hb'⟩,hd⟩⟩
  let pair (c : ℕ) (a : (↑A : Set ℕ)) : ℕ × ℕ :=
    (lastMultiple c a.val, lastMultiple c a.val + a.val)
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
    have ⟨hl, hr⟩ := lastMultiple_bounds (k+N) a.val (by omega)
    have hd := lastMultiple_dvd (k+N) a.val
    change pair (k+N) a ∈ L ×ˢ M
    rw [Finset.mem_product]
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega) hd, hl⟩,
      Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega) (dvd_add hd (dvd_refl _)),
         hr, by omega⟩⟩
  have h₁ : s.card ≤ L.card*M.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card_of_injOn (pair (k+N)) hpair (pairinj _).injOn
  let u (a : (↑A : Set ℕ)) := lastMultiple (k+N) a.val
  let v (a : (↑A : Set ℕ)) := u a + a.val
  let w (a : (↑A : Set ℕ)) := lastMultiple (k+2*N) a.val
  let z (a : (↑A : Set ℕ)) := w a + a.val
  let T := s.filter (fun a => z a < k+3*N)
  have v_eq (a : (↑A : Set ℕ)) : v a = u a + a.val := rfl
  have z_eq (a : (↑A : Set ℕ)) : z a = w a + a.val := rfl
  have ub (a : (↑A : Set ℕ)) : u a ≤ k+N ∧ k+N < v a :=
    lastMultiple_bounds (k+N) a.val (hN a).1
  have wb (a : (↑A : Set ℕ)) : w a ≤ k+2*N ∧ k+2*N < z a :=
    lastMultiple_bounds (k+2*N) a.val (hN a).1
  have wd (a : (↑A : Set ℕ)) : a.val ∣ w a := lastMultiple_dvd _ _
  have leftPair (a : (↑A : Set ℕ)) (haT : a ∈ T) : u a ∈ L ∧ v a ∈ M :=
    Finset.mem_product.mp (hpair a (Finset.mem_filter.mp haT).1)
  have rightPair (a : (↑A : Set ℕ)) (haT : a ∈ T) : w a ∈ M ∧ z a ∈ R := by
    obtain ⟨has,hz⟩ := Finset.mem_filter.mp haT
    have hna := hN a
    have hw := wb a
    have hza := z_eq a
    exact ⟨Finset.mem_filter.mpr ⟨memG has (by omega) (by omega) (wd a), by omega, hw.1⟩,
      Finset.mem_filter.mpr ⟨memG has (by omega) hz (dvd_add (wd a) (dvd_refl _)),hw.2⟩⟩
  have h₂ : T.card ≤ M.card*R.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+2*N)) ?_ (pairinj _).injOn
    intro a haT
    exact Finset.mem_product.mpr (rightPair a haT)
  -- At the open right endpoint, only the largest stride can lose its pair.
  have loss : s.card ≤ T.card+1 := by
    by_cases h : ∃ a ∈ s, k+3*N ≤ z a
    · obtain ⟨a,has,hza⟩ := h
      have hwa := wb a
      have hna := hN a
      have hzz := z_eq a
      have haN : a.val = N := by omega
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
      rw [he,Finset.card_erase_add_one has]
    · have he : T = s := by
        ext b
        simp only [T, Finset.mem_filter]
        exact ⟨And.left,fun hb => ⟨hb, lt_of_not_ge (fun hge => h ⟨b,hb,hge⟩)⟩⟩
      rw [he]
      omega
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
    have hd : a.val ∣ v a := dvd_add (lastMultiple_dvd (k+N) a.val) (dvd_refl _)
    rcases lt_trichotomy (v a) (w a) with h|h|h
    · have hgap := next_gap hd (wd a) h
      exact Or.inl ⟨Finset.mem_filter.mpr ⟨haT,by omega⟩,
        Finset.mem_filter.mpr ⟨haT,by omega⟩⟩
    · refine Or.inr ⟨Finset.mem_filter.mpr ⟨haT,h⟩,?_⟩
      by_cases hlow : 2*v a ≤ 2*k+3*N
      · exact Or.inl (Finset.mem_filter.mpr ⟨haT,hlow⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨haT,by omega⟩)
    · have hgap := next_gap (wd a) hd h
      have hn := hN a
      omega
  have sub₁ : T ⊆ P ∪ Q := by
    intro a h
    exact Finset.mem_union.mpr ((cover a h).elim (fun g => Or.inl g.1) And.right)
  have sub₂ : T ⊆ (P ∩ Q) ∪ C := by
    intro a h
    exact Finset.mem_union.mpr ((cover a h).elim
      (fun g => Or.inl (Finset.mem_inter.mpr g)) (fun g => Or.inr g.1))
  have b₁ := Finset.card_le_card sub₁
  have b₂ := (Finset.card_le_card sub₂).trans (Finset.card_union_le _ _)
  have ident := Finset.card_union_add_card_inter P Q
  have hqT : s.card-1 ≤ T.card := by omega
  have hd : 2*(s.card-1) ≤ L.card*Lo.card + Hi.card*R.card + L.card*R.card := by
    omega
  have h := inventory_nat (s.card-1) L.card M.card R.card Lo.card Hi.card
    (by omega) (hqT.trans h₂) hsplit hd
  rw [hG] at h
  exact h

/-- The exact finite neighborhood in the real open interval. -/
noncomputable def realNeighbors (N : ℕ) (x : ℝ) (a : ℕ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊+3*N+1)).filter
    (fun b => x < (b : ℝ) ∧ (b : ℝ) < x+3*(N : ℝ) ∧ a ∣ b)

theorem mem_realNeighbors (N a b : ℕ) (x : ℝ) :
    b ∈ realNeighbors N x a ↔
      x < (b : ℝ) ∧ (b : ℝ) < x+3*(N : ℝ) ∧ a ∣ b := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, h⟩
    have hx := Nat.lt_floor_add_one x
    have hh : (b : ℝ) < (⌊x⌋₊ : ℝ)+3*(N : ℝ)+1 := by linarith [h.2.1]
    exact_mod_cast hh

/-- The unrestricted bound holds for the actual neighborhood of every subset,
at every real start x >= 1. -/
theorem real_neighborhood_bound (A : Finset ℕ) (N : ℕ) (x : ℝ) (hx : 1 ≤ x)
    (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (s : Finset (↑A : Set ℕ)) :
    9*(s.card-1) ≤ (s.biUnion (fun a => realNeighbors N x a.val)).card^2 := by
  classical
  let k := ⌊x⌋₊
  have hb := integer_neighborhood_bound A N k ha s
  have hsub : (s.biUnion (fun a =>
      (Finset.Ioo k (k+3*N)).filter (fun b => a.val ∣ b))) ⊆
      s.biUnion (fun a => realNeighbors N x a.val) := by
    intro b h
    obtain ⟨a,has,hab⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hwin,hdvd⟩ := Finset.mem_filter.mp hab
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioo.mp hwin
    refine Finset.mem_biUnion.mpr ⟨a,has,(mem_realNeighbors N a.val b x).mpr ⟨?_,?_,hdvd⟩⟩
    · have hlt : x < (k : ℝ)+1 := Nat.lt_floor_add_one x
      have hh : ((k+1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hlo
      push_cast at hh
      exact hlt.trans_le hh
    · have hk : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hh : (b : ℝ) < ((k+3*N : ℕ) : ℝ) := by exact_mod_cast hhi
      push_cast at hh
      linarith
  have hcard := Finset.card_le_card hsub
  have hsq := Nat.mul_le_mul hcard hcard
  nlinarith

/-- Paying a Hall deficit from the quadratic bound loses no rounding unit. -/
theorem deficiency_payment (m s g r : ℕ) (hs : s ≤ m) (hr : r ≤ m)
    (hr10 : 10 ≤ r) (hstrict : (r-1)^2 < 9*(m-1))
    (hbound : 9*(s-1) ≤ g^2) :
    r ≤ m-s+g := by
  by_contra h
  have hspos : 1 ≤ s := by omega
  let a := r-1
  let d := m-s
  let e := a-d
  have ha : 9 ≤ a := by dsimp [a]; omega
  have had : a = d+e := by dsimp [a,d,e]; omega
  have hg : g ≤ e := by dsimp [a,d,e]; omega
  have hm : m-1 = s-1+d := by dsimp [d]; omega
  have hge := Nat.mul_le_mul hg hg
  have had9 := Nat.mul_le_mul_right d ha
  have hstrict' : a^2 < 9*(m-1) := hstrict
  have hid : a^2 = e^2+a*d+e*d := by rw [had]; ring
  nlinarith

/-- Finite partial Hall, with a shared set of dummy marks accounting for
the permissible unmatched indices. -/
theorem partial_hall {α : Type*} [Fintype α] (t : α → Finset ℕ) (r : ℕ)
    (hr : r ≤ Fintype.card α)
    (h : ∀ s : Finset α, r ≤ Fintype.card α-s.card+(s.biUnion t).card) :
    ∃ a : Fin r → α, ∃ b : Fin r → ℕ,
      Function.Injective a ∧ Function.Injective b ∧ ∀ i, b i ∈ t (a i) := by
  classical
  let d := Fintype.card α-r
  let t' (a : α) : Finset (ℕ ⊕ Fin d) := (t a).disjSum Finset.univ
  have hall : ∀ s : Finset α, s.card ≤ (s.biUnion t').card := by
    intro s
    by_cases hs : s.Nonempty
    · have he : s.biUnion t' = (s.biUnion t).disjSum (Finset.univ : Finset (Fin d)) := by
        ext z
        rcases z with b | b
        · simp [t', Finset.mem_biUnion]
        · simp only [t', Finset.mem_biUnion, Finset.inr_mem_disjSum,
            Finset.mem_univ, and_true, iff_true]
          exact hs
      rw [he, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
      have hsle : s.card ≤ Fintype.card α := Finset.card_le_univ s
      have hp := h s
      dsimp [d]
      omega
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [he]
  obtain ⟨f,hfi,hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t').mp hall
  let H := (Finset.univ : Finset α).image f
  have hsize : H.card = Fintype.card α := by
    simp [H, Finset.card_image_of_injective _ hfi]
  have hright : H.toRight.card ≤ d := by
    simpa using (Finset.card_le_univ H.toRight)
  have hsum := Finset.card_toLeft_add_card_toRight (u := H)
  have hleft : r ≤ H.toLeft.card := by dsimp [d] at hright; omega
  let b := H.toLeft.orderEmbOfCardLe hleft
  have hp (i : Fin r) : ∃ a : α, f a = Sum.inl (b i) := by
    have hb : b i ∈ H.toLeft := Finset.orderEmbOfCardLe_mem _ _ _
    have hh : Sum.inl (b i) ∈ H := Finset.mem_toLeft.mp hb
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hh
    exact ⟨a,ha⟩
  let a (i : Fin r) : α := Classical.choose (hp i)
  have ha (i : Fin r) : f (a i) = Sum.inl (b i) := Classical.choose_spec (hp i)
  refine ⟨a,b,?_,b.injective,?_⟩
  · intro i j hij
    apply b.injective
    exact Sum.inl.inj ((ha i).symm.trans ((congrArg f hij).trans (ha j)))
  · intro i
    have hh := hf (a i)
    rw [ha i] at hh
    exact Finset.inl_mem_disjSum.mp hh

/-- All-real open-window matching at every rank allowed by the strict square test. -/
theorem matching_of_square_large (m r : ℕ) (hr : r ≤ m) (hr10 : 10 ≤ r)
    (hstrict : (r-1)^2 < 9*(m-1)) :
    Erdos650Three.Good m r := by
  intro N A hA hcard x hx
  classical
  let t (a : (↑A : Set ℕ)) := realNeighbors N x a.val
  have hm : Fintype.card (↑A : Set ℕ) = m := by simpa using hcard
  have hall : ∀ s : Finset (↑A : Set ℕ),
      r ≤ Fintype.card (↑A : Set ℕ)-s.card+(s.biUnion t).card := by
    intro s
    rw [hm]
    have hs : s.card ≤ m := calc
      s.card ≤ Fintype.card (↑A : Set ℕ) := Finset.card_le_univ s
      _ = m := hm
    exact deficiency_payment m s.card (s.biUnion t).card r hs hr hr10 hstrict
      (real_neighborhood_bound A N x hx
        (fun a ha => Finset.mem_Icc.mp (hA ha)) s)
  obtain ⟨a,b,hai,hbi,hb⟩ := partial_hall t r
    (calc r ≤ m := hr
          _ = Fintype.card (↑A : Set ℕ) := hm.symm) hall
  refine ⟨fun i => (a i).val,b,Subtype.val_injective.comp hai,hbi,
    fun i => (a i).property,?_,?_⟩
  · intro i
    exact ⟨((mem_realNeighbors N (a i).val (b i) x).mp (hb i)).1,
      ((mem_realNeighbors N (a i).val (b i) x).mp (hb i)).2.1⟩
  · intro i
    exact ((mem_realNeighbors N (a i).val (b i) x).mp (hb i)).2.2

theorem good_mono {m r s : ℕ} (h : Erdos650Three.Good m r) (hs : s ≤ r) :
    Erdos650Three.Good m s := by
  intro N A hA hcard x hx
  obtain ⟨a,b,hai,hbi,ha,hb,hab⟩ := h N A hA hcard x hx
  let e (i : Fin s) : Fin r := ⟨i.val,lt_of_lt_of_le i.isLt hs⟩
  have hei : Function.Injective e := by
    intro i j hij
    exact Fin.ext (congrArg (fun z : Fin r => z.val) hij)
  exact ⟨a ∘ e,b ∘ e,hai.comp hei,hbi.comp hei,
    fun i => ha (e i),fun i => hb (e i),fun i => hab (e i)⟩

/-- Exact-rank version, including small ranks via the certified ten-point proof. -/
theorem matching_of_square (m r : ℕ) (hr : r ≤ m)
    (hstrict : (r-1)^2 < 9*(m-1)) : Erdos650Three.Good m r := by
  by_cases hr10 : 10 ≤ r
  · exact matching_of_square_large m r hr hr10 hstrict
  · by_cases hm : m ≤ 10
    · exact good_mono ((Erdos650Three.good_iff_scale m m).mpr
        (Erdos650.matching_of_card_le_ten m hm)) hr
    · exact good_mono (matching_of_square_large m 10 (by omega) (by decide)
        (by norm_num; omega)) (by omega)

theorem good_upper {m r : ℕ} (h : Erdos650Three.Good m r) : r ≤ m := by
  classical
  let A : Finset ℕ := Finset.Icc 1 m
  have hA : A.card = m := by simp [A]
  obtain ⟨a,b,hai,hbi,ha,hb,hab⟩ :=
    h m A (by exact fun _ ha => ha) hA 1 (by norm_num)
  have hi : Function.Injective (fun i => (⟨a i,ha i⟩ : (↑A : Set ℕ))) :=
    fun _ _ eq => hai (congrArg Subtype.val eq)
  simpa [hA] using Fintype.card_le_of_injective _ hi

theorem f3_upper (m : ℕ) : Erdos650Three.f3 m ≤ m := by
  unfold Erdos650Three.f3
  apply csSup_le
  · refine ⟨0,?_⟩
    intro N A hA hcard x hx
    refine ⟨Fin.elim0,Fin.elim0,?_,?_,?_,?_,?_⟩
    · intro i j h
      exact Fin.elim0 i
    · intro i j h
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  · exact fun _ h => good_upper h

theorem rank_le_f3 (m r : ℕ) (hr : r ≤ m)
    (hstrict : (r-1)^2 < 9*(m-1)) : r ≤ Erdos650Three.f3 m := by
  unfold Erdos650Three.f3
  exact le_csSup ⟨m,fun _ h => good_upper h⟩ (matching_of_square m r hr hstrict)

/-- Global coefficient-three lower bound, expressed without rounding or square roots.
It holds from m=8 onward; the cases below eight are already exact. -/
theorem f3_square_lower (m : ℕ) (hm : 8 ≤ m) :
    9*(m-1) ≤ (Erdos650Three.f3 m)^2 := by
  by_cases hm10 : m ≤ 10
  · rw [Erdos650Three.f3_eq_self_of_le_ten m hm10]
    have hc : m=8 ∨ m=9 ∨ m=10 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  · by_contra h
    have hstrict : (Erdos650Three.f3 m)^2 < 9*(m-1) := by omega
    have hu := f3_upper m
    have hlt : Erdos650Three.f3 m < m := by
      by_contra hn
      have he : Erdos650Three.f3 m = m := by omega
      rw [he] at hstrict
      have h11 : 11 ≤ m := by omega
      have hsub : m-1+1=m := by omega
      have hprod := Nat.mul_le_mul_left m (show 9 ≤ m by omega)
      nlinarith
    have hbad := rank_le_f3 m (Erdos650Three.f3 m+1) (by omega) (by simpa using hstrict)
    omega

/-- Equality of the inventory relaxation is possible at every balanced scale.
Thus these three cardinal capacities alone cannot improve the coefficient nine. -/
theorem balanced_inventory (t : ℕ) :
    9*(t^2) = (t+t+t)^2 ∧
    t^2 ≤ t*t ∧ 2*(t^2) ≤ t*t + 0*t + t*t := by
  constructor
  · ring
  constructor
  · nlinarith
  · nlinarith

/-- Small-size exclusion is material in the global polynomial consequence. -/
theorem small_square_falsifier :
    ¬ 9*(2-1) ≤ (Erdos650Three.f3 2)^2 := by
  rw [Erdos650Three.f3_eq_self_of_le_ten 2 (by decide)]
  decide

/-- Removing the one lost stride is already false at an integer endpoint. -/
theorem endpoint_loss_falsifier :
    ¬ 9*1 ≤ ((Finset.Ioo 1 (1+3*1)).filter (fun b : ℕ => 1 ∣ b)).card^2 := by
  decide

#print axioms inventory_real
#print axioms inventory_nat
#print axioms integer_neighborhood_bound
#print axioms mem_realNeighbors
#print axioms real_neighborhood_bound
#print axioms deficiency_payment
#print axioms partial_hall
#print axioms matching_of_square_large
#print axioms good_mono
#print axioms matching_of_square
#print axioms good_upper
#print axioms f3_upper
#print axioms rank_le_f3
#print axioms f3_square_lower
#print axioms balanced_inventory
#print axioms small_square_falsifier
#print axioms endpoint_loss_falsifier

end Erdos650Inventory

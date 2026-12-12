/- Open 3N matching. Hall setup and real transport adapted from Lab #112,
   4288a1ec49e6ca42aa753f5406b81325152a27ac. The middle split,
   outer-pair injection and shifted loss estimate are used together. -/
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max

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
    rcases hm with h|h|h|h|h|h|h|h|h|h|h <;> subst m <;> omega
  rcases hp with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> omega

private theorem next_gap {a b c : ℕ} (hb : a ∣ b) (hc : a ∣ c) (hlt : b < c) :
    b+a ≤ c := by
  have := Nat.le_of_dvd (show 0 < c-b by omega) (Nat.dvd_sub hc hb)
  omega

private theorem integer_matching (A : Finset ℕ) (N k : ℕ) (hA : A.card ≤ 11)
    (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    ∃ f : (↑A : Set ℕ) → ℕ, Function.Injective f ∧
      ∀ a, k < f a ∧ f a < k+3*N ∧ a.val ∣ f a := by
  classical
  let t (a : (↑A : Set ℕ)) : Finset ℕ := (Finset.Ioo k (k+3*N)).filter (fun b => a.val ∣ b)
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
  -- A missing right crossing forces both boundary marks. Move the first
  -- cut left by one integer, replacing the last middle mark by the first boundary.
  have loss : s.card ≤ T.card+1 ∧
      (s.card = T.card ∨ T.card ≤ (L.card-1)*M.card) := by
    by_cases h : ∃ a ∈ s, k+3*N ≤ z a
    · obtain ⟨a,has,hza⟩ := h
      have hwa := wb a
      have hna := hN a
      have hzz := z_eq a
      have haN : a.val = N := by omega
      have hw2 : w a = k+2*N := by omega
      have hd2 : a.val ∣ k+2*N := by rw [← hw2]; exact wd a
      have hd1 : a.val ∣ k+N := by
        rw [show k+N = k+2*N-a.val by omega]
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
      refine ⟨hsize.ge,Or.inr ?_⟩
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
        have hbd := lastMultiple_bounds (k+N-1) b.val hnb.1
        have hdd := lastMultiple_dvd (k+N-1) b.val
        rw [Finset.mem_product]
        dsimp only [pair]
        refine ⟨Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
          ⟨memG hbs (by omega) (by omega) hdd, by omega⟩⟩, ?_⟩
        apply Finset.mem_insert.mpr
        by_cases eq : lastMultiple (k+N-1) b.val + b.val = k+N
        · exact Or.inl eq
        · exact Or.inr (Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr
            ⟨memG hbs (by omega) (by omega) (dvd_add hdd (dvd_refl _)),by omega,by omega⟩⟩)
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
  exact profile s.card T.card L.card M.card R.card Lo.card Hi.card
    (hcard.trans hA) (by omega) h₁ h₂ loss.1 loss.2 hsplit (by omega) (by omega)

theorem fScale_three_eleven : fScale 3 11 = 11 := by
  have hvalid : ∀ (N : ℕ) (A : Finset ℕ), A.card = 11 →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (3 * (N : ℝ)) 11 := by
    intro N A hA hb x hx
    classical
    let k := ⌊x⌋₊
    obtain ⟨f, hfi, hf⟩ := integer_matching A N k hA.le hb
    let e : Fin 11 ≃ (↑A : Set ℕ) :=
      (Fintype.equivFinOfCardEq (by simpa using hA)).symm
    refine ⟨fun i => (e i).val, f ∘ e, Subtype.val_injective.comp e.injective,
      hfi.comp e.injective, fun i => (e i).property, ?_, fun i => (hf (e i)).2.2⟩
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
  have hupper (r : ℕ) (hr : ∀ (N : ℕ) (A : Finset ℕ), A.card = 11 →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (3 * (N : ℝ)) r) : r ≤ 11 := by
    let A : Finset ℕ := Finset.Icc 1 11
    have hA : A.card = 11 := by decide
    obtain ⟨a,b,hai,hbi,ha,hb,hab⟩ :=
      hr 11 A hA (by intro a ha; exact Finset.mem_Icc.mp ha) 1 (by norm_num)
    have hi : Function.Injective (fun i => (⟨a i, ha i⟩ : (↑A : Set ℕ))) :=
      fun _ _ eq => hai (congrArg Subtype.val eq)
    have hc := Fintype.card_le_of_injective _ hi
    simpa [hA] using hc
  unfold fScale
  apply le_antisymm
  · exact csSup_le ⟨11,hvalid⟩ (fun r hr => hupper r hr)
  · exact le_csSup ⟨11,fun r hr => hupper r hr⟩ hvalid

#print axioms profile
#print axioms fScale_three_eleven
end Erdos650HalfCut


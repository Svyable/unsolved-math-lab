import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 4000000

namespace Erdos650TenTransport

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

private lemma deficient_profile (s m l r : Nat)
    (hs : s ≤ 10) (hd : m+l+r < s)
    (hl : s ≤ m*l) (hr : s ≤ m*r+1) :
    s=10 ∧ m=5 ∧ l=2 ∧ r=2 := by
  have hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨
      m=6 ∨ m=7 ∨ m=8 ∨ m=9 := by omega
  rcases hm with h|h|h|h|h|h|h|h|h|h <;> subst m <;> omega

private lemma two_mem (F : Finset ℕ) (h : F.card = 2) {z : ℕ}
    (hz : z ∈ F) :
    z = F.orderEmbOfFin h 0 ∨ z = F.orderEmbOfFin h 1 := by
  have hz' : z ∈ Set.range (F.orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]
    exact hz
  obtain ⟨i, hi⟩ := hz'
  fin_cases i
  · exact Or.inl hi.symm
  · exact Or.inr hi.symm

private lemma five_mem (F : Finset ℕ) (h : F.card = 5) {z : ℕ}
    (hz : z ∈ F) :
    z = F.orderEmbOfFin h 0 ∨ z = F.orderEmbOfFin h 1 ∨
    z = F.orderEmbOfFin h 2 ∨ z = F.orderEmbOfFin h 3 ∨
    z = F.orderEmbOfFin h 4 := by
  have hz' : z ∈ Set.range (F.orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]
    exact hz
  obtain ⟨i, hi⟩ := hz'
  fin_cases i
  · exact Or.inl hi.symm
  · exact Or.inr (Or.inl hi.symm)
  · exact Or.inr (Or.inr (Or.inl hi.symm))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hi.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hi.symm)))

private theorem integer_matching (A : Finset ℕ) (N k : ℕ) (hA : A.card ≤ 10)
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
  have hleftmap : ∀ a ∈ s, pair (k+N) a ∈ L ×ˢ M := by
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
    exact Finset.card_le_card_of_injOn (pair (k+N)) hleftmap (pairinj _).injOn
  let s' := s.filter (fun a => a.val < N)
  have hdropped : s.card ≤ s'.card + 1 := by
    by_cases h : ∃ a ∈ s, a.val = N
    · obtain ⟨a, hsa, haN⟩ := h
      have he : s' = s.erase a := by
        ext b
        simp only [s', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hb, hlt⟩
          refine ⟨fun eq => ?_, hb⟩
          subst b
          omega
        · rintro ⟨hne, hb⟩
          refine ⟨hb, lt_of_le_of_ne (hN b).2 ?_⟩
          intro hval
          exact hne (Subtype.ext (hval.trans haN.symm))
      rw [he, Finset.card_erase_add_one hsa]
    · have he : s' = s := by
        ext b
        simp only [s', Finset.mem_filter]
        exact ⟨And.left, fun hb => ⟨hb,
          lt_of_le_of_ne (hN b).2 (fun eq => h ⟨b,hb,eq⟩)⟩⟩
      rw [he]
      omega
  have h₂ : s'.card ≤ M.card*R.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+2*N)) ?_ (pairinj _).injOn
    intro a hsa
    change a ∈ s' at hsa
    obtain ⟨has, han⟩ := Finset.mem_filter.mp hsa
    have ⟨ha0, _⟩ := hN a
    have ⟨hl, hr⟩ := lastMultiple_bounds (k+2*N) a.val (by omega)
    have hd := lastMultiple_dvd (k+2*N) a.val
    change pair (k+2*N) a ∈ M ×ˢ R
    rw [Finset.mem_product]
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG has (by omega) (by omega) hd, by omega, hl⟩,
      Finset.mem_filter.mpr ⟨memG has (by omega) (by omega) (dvd_add hd (dvd_refl _)), hr⟩⟩
  have hcard : s.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun a _ => a.property) ?_
    exact Subtype.val_injective.injOn
  by_contra! hbad
  change G.card < s.card at hbad
  have hd : M.card+L.card+R.card < s.card := by omega
  obtain ⟨hs10,hm5,hl2,hr2⟩ :=
    deficient_profile s.card M.card L.card R.card (hcard.trans hA) hd
      (by simpa [Nat.mul_comm] using h₁) (by omega)
  have hfull : s.image (pair (k+N)) = L ×ˢ M := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      exact hleftmap a ha
    · rw [Finset.card_image_of_injective _ (pairinj _), Finset.card_product,
          hl2, hm5, hs10] <;> decide
  have sat (w t₀ : ℕ) (hw : w ∈ L) (ht : t₀ ∈ M) :
      ∃ a ∈ s, t₀ = w+a.val ∧ a.val ∣ w ∧ a.val ≤ N := by
    have hwt : (w,t₀) ∈ L ×ˢ M := Finset.mem_product.mpr ⟨hw,ht⟩
    rw [← hfull] at hwt
    obtain ⟨a,has,he⟩ := Finset.mem_image.mp hwt
    have hf := congrArg Prod.fst he
    have hg := congrArg Prod.snd he
    simp only [pair] at hf hg
    refine ⟨a,has,by omega,?_,(hN a).2⟩
    rw [← hf]
    exact lastMultiple_dvd _ _
  let u := L.orderEmbOfFin hl2 0
  let v := L.orderEmbOfFin hl2 1
  let t1 := M.orderEmbOfFin hm5 0
  let t2 := M.orderEmbOfFin hm5 1
  let t3 := M.orderEmbOfFin hm5 2
  let t4 := M.orderEmbOfFin hm5 3
  let t5 := M.orderEmbOfFin hm5 4
  let p := R.orderEmbOfFin hr2 0
  let q := R.orderEmbOfFin hr2 1
  have hu : u ∈ L := L.orderEmbOfFin_mem hl2 0
  have hv : v ∈ L := L.orderEmbOfFin_mem hl2 1
  have ht1 : t1 ∈ M := M.orderEmbOfFin_mem hm5 0
  have ht2 : t2 ∈ M := M.orderEmbOfFin_mem hm5 1
  have ht3 : t3 ∈ M := M.orderEmbOfFin_mem hm5 2
  have ht4 : t4 ∈ M := M.orderEmbOfFin_mem hm5 3
  have ht5 : t5 ∈ M := M.orderEmbOfFin_mem hm5 4
  have hp : p ∈ R := R.orderEmbOfFin_mem hr2 0
  have huv : u < v := (L.orderEmbOfFin hl2).strictMono (by decide : (0 : Fin 2) < 1)
  have ht12 : t1 < t2 := (M.orderEmbOfFin hm5).strictMono (by decide : (0 : Fin 5) < 1)
  have ht23 : t2 < t3 := (M.orderEmbOfFin hm5).strictMono (by decide : (1 : Fin 5) < 2)
  have ht34 : t3 < t4 := (M.orderEmbOfFin hm5).strictMono (by decide : (2 : Fin 5) < 3)
  have ht45 : t4 < t5 := (M.orderEmbOfFin hm5).strictMono (by decide : (3 : Fin 5) < 4)
  have hpq : p < q := (R.orderEmbOfFin hr2).strictMono (by decide : (0 : Fin 2) < 1)
  have lbound {z : ℕ} (hz : z ∈ L) : z ≤ k+N := (Finset.mem_filter.mp hz).2
  have mbound {z : ℕ} (hz : z ∈ M) : k+N < z ∧ z ≤ k+2*N :=
    (Finset.mem_filter.mp hz).2
  have rbnd {z : ℕ} (hz : z ∈ R) : k+2*N < z := (Finset.mem_filter.mp hz).2
  have hvt : v < t1 := by have := lbound hv; have := mbound ht1; omega
  have htp : t5 < p := by have := mbound ht5; have := rbnd hp; omega
  have hsucc (w z : ℕ) (hw : w ∈ L) (hz : z ∈ M) : 2*z-w ∈ G := by
    obtain ⟨a,has,he,hdvd,han⟩ := sat w z hw hz
    have hb := mbound hz
    have hlt : z+a.val < k+3*N := by
      by_contra! h
      obtain ⟨a',_,he',_,han'⟩ := sat u z hu hz
      have hvb := lbound hv
      omega
    have hdz : a.val ∣ z := by rw [he]; exact dvd_add hdvd (dvd_refl _)
    have hds : a.val ∣ z+a.val := dvd_add hdz (dvd_refl _)
    rw [show 2*z-w = z+a.val by omega]
    exact memG has (by omega) hlt hds
  have gmem {z : ℕ} (hz : z ∈ G) :
      z=u ∨ z=v ∨ z=t1 ∨ z=t2 ∨ z=t3 ∨ z=t4 ∨ z=t5 ∨ z=p ∨ z=q := by
    rw [← heq, Finset.mem_union, Finset.mem_union] at hz
    rcases hz with (h|h)|h
    · have h' := two_mem L hl2 h
      change z=u ∨ z=v at h'
      omega
    · have h' := five_mem M hm5 h
      change z=t1 ∨ z=t2 ∨ z=t3 ∨ z=t4 ∨ z=t5 at h'
      omega
    · have h' := two_mem R hr2 h
      change z=p ∨ z=q at h'
      omega
  have htop : p = 2*t5-v := by
    have hsu := gmem (hsucc u t5 hu ht5)
    have hsv := gmem (hsucc v t5 hv ht5)
    omega
  have e4 : 2*t4-v=t5 := by
    have h := gmem (hsucc v t4 hv ht4)
    omega
  have e3 : 2*t3-v=t4 := by
    have h := gmem (hsucc v t3 hv ht3)
    omega
  have e2 : 2*t2-v=t3 := by
    have h := gmem (hsucc v t2 hv ht2)
    omega
  have e1 : 2*t1-v=t2 := by
    have h := gmem (hsucc v t1 hv ht1)
    omega
  obtain ⟨a,has,he,hdvd,_⟩ := sat v t1 hv ht1
  have hz : v+3*a.val ∈ G := by
    have hb := mbound ht1
    have hb' := mbound ht3
    have hmul : a.val ∣ 3*a.val := ⟨3, Nat.mul_comm _ _⟩
    exact memG has (by omega) (by omega) (dvd_add hdvd hmul)
  have h := gmem hz
  omega

theorem fScale_three_ten : fScale 3 10 = 10 := by
  have hvalid : ∀ (N : ℕ) (A : Finset ℕ), A.card = 10 →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (3 * (N : ℝ)) 10 := by
    intro N A hA hb x hx
    classical
    let k := ⌊x⌋₊
    obtain ⟨f, hfi, hf⟩ := integer_matching A N k hA.le hb
    let e : Fin 10 ≃ (↑A : Set ℕ) :=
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
  have hupper (r : ℕ) (hr : ∀ (N : ℕ) (A : Finset ℕ), A.card = 10 →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (3 * (N : ℝ)) r) : r ≤ 10 := by
    let A : Finset ℕ := Finset.Icc 1 10
    have hA : A.card = 10 := by decide
    obtain ⟨a,b,hai,hbi,ha,hb,hab⟩ :=
      hr 10 A hA (by intro a ha; exact Finset.mem_Icc.mp ha) 1 (by norm_num)
    have hi : Function.Injective (fun i => (⟨a i, ha i⟩ : (↑A : Set ℕ))) :=
      fun _ _ eq => hai (congrArg Subtype.val eq)
    have hc := Fintype.card_le_of_injective _ hi
    simpa [hA] using hc
  unfold fScale
  apply le_antisymm
  · exact csSup_le ⟨10,hvalid⟩ (fun r hr => hupper r hr)
  · exact le_csSup ⟨10,fun r hr => hupper r hr⟩ hvalid

#print axioms fScale_three_ten
end Erdos650TenTransport

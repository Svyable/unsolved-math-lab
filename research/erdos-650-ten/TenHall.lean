import Erdos650Nine
import TenCore
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
The ten-point Hall transport for the open three-length window.
The unchanged Erdos650Nine dependency is from lab PR #99, commit
4911121d8841980d9af4215ecae12a4990db9c3b. Its exact fScale / HasMatching
statements are used here. This file extends the finite TenCore rather than
assuming any Hall-to-profile implication.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
namespace Erdos650.Ten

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

theorem integer_matching (A : Finset ℕ) (N k : ℕ) (hA : A.card ≤ 10)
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
  have h₁ : s.card ≤ L.card*M.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+N)) ?_ (pairinj _).injOn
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
  by_contra hbad
  change ¬ s.card ≤ G.card at hbad
  have hdef : M.card + L.card + R.card < s.card := by omega
  obtain ⟨hs10, hm5, hl2, hr2⟩ := Erdos650Ten.unique_deficiency
    s.card M.card L.card R.card (hcard.trans hA) hdef
    (by simpa [Nat.mul_comm] using h₁) (by omega)
  let l : Fin 2 → ℕ := L.orderEmbOfFin hl2
  let m : Fin 5 → ℕ := M.orderEmbOfFin hm5
  let r : Fin 2 → ℕ := R.orderEmbOfFin hr2
  have lmem (i : Fin 2) : l i ∈ L := L.orderEmbOfFin_mem hl2 i
  have mmem (i : Fin 5) : m i ∈ M := M.orderEmbOfFin_mem hm5 i
  have rmem (i : Fin 2) : r i ∈ R := R.orderEmbOfFin_mem hr2 i
  have lb (i : Fin 2) : l i ≤ k+N := (Finset.mem_filter.mp (lmem i)).2
  have mb (i : Fin 5) : k+N < m i ∧ m i ≤ k+2*N :=
    (Finset.mem_filter.mp (mmem i)).2
  have rb (i : Fin 2) : k+2*N < r i := (Finset.mem_filter.mp (rmem i)).2
  have hlo : l 0 < l 1 := (L.orderEmbOfFin hl2).strictMono (by decide)
  have hm01 : m 0 < m 1 := (M.orderEmbOfFin hm5).strictMono (by decide)
  have hm12 : m 1 < m 2 := (M.orderEmbOfFin hm5).strictMono (by decide)
  have hm23 : m 2 < m 3 := (M.orderEmbOfFin hm5).strictMono (by decide)
  have hm34 : m 3 < m 4 := (M.orderEmbOfFin hm5).strictMono (by decide)
  have hro : r 0 < r 1 := (R.orderEmbOfFin hr2).strictMono (by decide)
  have hlm : l 1 < m 0 := by have := lb 1; have := mb 0; omega
  have hmr : m 4 < r 0 := by have := mb 4; have := rb 0; omega
  have allNine (z : ℕ) (hz : z ∈ G) :
      Erdos650Ten.Nine (l 0) (l 1) (m 0) (m 1) (m 2) (m 3) (m 4) (r 0) (r 1) z := by
    have hz' : z ∈ L ∪ M ∪ R := by rw [heq]; exact hz
    rcases Finset.mem_union.mp hz' with hzLM | hzR
    · rcases Finset.mem_union.mp hzLM with hzL | hzM
      · have hh : z ∈ Set.range (L.orderEmbOfFin hl2) := by
          rw [Finset.range_orderEmbOfFin]; exact hzL
        obtain ⟨i, hi⟩ := hh
        change l i = z at hi
        subst z
        fin_cases i <;> simp [Erdos650Ten.Nine]
      · have hh : z ∈ Set.range (M.orderEmbOfFin hm5) := by
          rw [Finset.range_orderEmbOfFin]; exact hzM
        obtain ⟨i, hi⟩ := hh
        change m i = z at hi
        subst z
        fin_cases i <;> simp [Erdos650Ten.Nine]
    · have hh : z ∈ Set.range (R.orderEmbOfFin hr2) := by
        rw [Finset.range_orderEmbOfFin]; exact hzR
      obtain ⟨i, hi⟩ := hh
      change r i = z at hi
      subst z
      fin_cases i <;> simp [Erdos650Ten.Nine]
  have pairmem (a : (↑A : Set ℕ)) (hsa : a ∈ s) :
      pair (k+N) a ∈ L ×ˢ M := by
    have ⟨ha0, han⟩ := hN a
    have ⟨hl, hr⟩ := lastMultiple_bounds (k+N) a.val (by omega)
    have hd := lastMultiple_dvd (k+N) a.val
    rw [Finset.mem_product]
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega) hd, hl⟩,
      Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega) (dvd_add hd (dvd_refl _)),
        hr, by omega⟩⟩
  have image_eq : s.image (pair (k+N)) = L ×ˢ M := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a, hsa, rfl⟩ := Finset.mem_image.mp hz
      exact pairmem a hsa
    · rw [Finset.card_image_of_injective _ (pairinj _), Finset.card_product, hs10, hl2, hm5]
  have sat (w t : ℕ) (hw : w ∈ L) (ht : t ∈ M) :
      ∃ a ∈ s, a.val ∣ w ∧ t = w+a.val := by
    have hz : (w,t) ∈ s.image (pair (k+N)) := by
      rw [image_eq]
      exact Finset.mem_product.mpr ⟨hw,ht⟩
    obtain ⟨a, hsa, he⟩ := Finset.mem_image.mp hz
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    change lastMultiple (k+N) a.val = w at he₁
    change lastMultiple (k+N) a.val+a.val = t at he₂
    refine ⟨a,hsa,?_,by omega⟩
    rw [← he₁]
    exact lastMultiple_dvd _ _
  have top_strict : m 4 < k+2*N := by
    obtain ⟨a,_,_,he⟩ := sat (l 0) (m 4) (lmem 0) (mmem 4)
    have := (hN a).2
    have := lb 1
    omega
  have mtop (j : Fin 5) : m j ≤ m 4 :=
    (M.orderEmbOfFin hm5).monotone (by omega)
  have nextmem (i : Fin 2) (j : Fin 5) : 2*m j-l i ∈ G := by
    obtain ⟨a,has,hd,he⟩ := sat (l i) (m j) (lmem i) (mmem j)
    have haN := (hN a).2
    have hma : a.val ∣ m j := by rw [he]; exact dvd_add hd (dvd_refl _)
    have hz : 2*m j-l i = m j+a.val := by omega
    rw [hz]
    apply memG has
    · have := (mb j).1; omega
    · have := mtop j; omega
    · exact dvd_add hma (dvd_refl _)
  have htop : r 0 = 2*m 4-l 1 := by
    have ha := allNine _ (nextmem 1 4)
    have hb := allNine _ (nextmem 0 4)
    unfold Erdos650Ten.Nine at ha hb
    omega
  have ha := allNine _ (nextmem 1 0)
  have hb := allNine _ (nextmem 1 1)
  have hc := allNine _ (nextmem 1 2)
  have hd := allNine _ (nextmem 1 3)
  have hfour : 2*m 3-l 1=m 4 := by
    unfold Erdos650Ten.Nine at hd
    omega
  have hthree : 2*m 2-l 1=m 3 := by
    unfold Erdos650Ten.Nine at hc
    omega
  have htwo : 2*m 1-l 1=m 2 := by
    unfold Erdos650Ten.Nine at hb
    omega
  have hone : 2*m 0-l 1=m 1 := by
    unfold Erdos650Ten.Nine at ha
    omega
  have htriple : l 1+3*(m 0-l 1) ∈ G := by
    obtain ⟨a,has,had,he⟩ := sat (l 1) (m 0) (lmem 1) (mmem 0)
    have hz : m 0-l 1=a.val := by omega
    apply memG has
    · have := (mb 1).1; omega
    · have hbnd : m 2 < k+3*N := by
        have := (mb 2).2
        have := (hN a).1
        have := (hN a).2
        omega
      omega
    · rw [hz]
      exact dvd_add had (dvd_mul_left _ _)
  exact Erdos650Ten.saturated_impossible
    (l 0) (l 1) (m 0) (m 1) (m 2) (m 3) (m 4) (r 0) (r 1)
    hlo hlm hm01 hm12 hm23 hm34 hmr hro htop ha hb hc hd
    (allNine _ htriple)


/-- An open integer window inside the requested real window suffices.
    This includes integral endpoints and the exceptional stride `a = N`. -/
theorem hasMatching_three_of_card_le_ten (A : Finset ℕ) (N : ℕ)
    (hA : A.card ≤ 10) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (x : ℝ) (hx : 1 ≤ x) : HasMatching A x (3*(N : ℝ)) A.card := by
  classical
  let k := ⌊x⌋₊
  obtain ⟨f, hfi, hf⟩ := integer_matching A N k hA ha
  let e : Fin A.card ≃ (↑A : Set ℕ) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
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

theorem fScale_three_eq_self_of_le_ten (m : ℕ) (hm : m ≤ 10) :
    fScale 3 m = m := by
  have hvalid : ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x →
        HasMatching A x (3*(N : ℝ)) m := by
    intro N A hA hb x hx
    have h := hasMatching_three_of_card_le_ten A N (by omega) hb x hx
    simpa [hA] using h
  have hupper (r : ℕ) (hr : ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x →
        HasMatching A x (3*(N : ℝ)) r) : r ≤ m := by
    let A : Finset ℕ := Finset.Icc 1 m
    have hA : A.card = m := by simp [A]
    obtain ⟨a,b,hai,_,ha,_,_⟩ :=
      hr m A hA (by intro a ha; exact Finset.mem_Icc.mp ha) 1 (by norm_num)
    have hi : Function.Injective (fun i => (⟨a i, ha i⟩ : (↑A : Set ℕ))) :=
      fun _ _ eq => hai (congrArg Subtype.val eq)
    have hc := Fintype.card_le_of_injective _ hi
    simpa [hA] using hc
  unfold fScale
  apply le_antisymm
  · exact csSup_le ⟨m,hvalid⟩ (fun r hr => hupper r hr)
  · exact le_csSup ⟨m,fun r hr => hupper r hr⟩ hvalid

theorem fScale_three_ten : fScale 3 10 = 10 :=
  fScale_three_eq_self_of_le_ten 10 (by decide)

end Erdos650.Ten

#print axioms Erdos650.Ten.integer_matching
#print axioms Erdos650.Ten.hasMatching_three_of_card_le_ten
#print axioms Erdos650.Ten.fScale_three_eq_self_of_le_ten
#print axioms Erdos650.Ten.fScale_three_ten

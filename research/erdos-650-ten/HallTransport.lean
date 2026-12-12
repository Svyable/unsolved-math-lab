import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Sort
import TenCore

/- Hall transport from Svyable/unsolved-math-lab PR #99 (4911121d) and
   the saturation core of #109 (0cb0945e). Candidate, exact-head CI required.
   The original 2N problem is not the theorem addressed here. -/

namespace Erdos650
set_option maxHeartbeats 4000000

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
  by_contra! hbad
  change G.card < s.card at hbad
  obtain ⟨hs10, hm5, hl2, hr2⟩ :=
    Erdos650Ten.unique_deficiency s.card M.card L.card R.card
      (hcard.trans hA) (by omega) (by simpa [Nat.mul_comm] using h₁) (by omega)
  have himage : s.image (pair (k+N)) = L ×ˢ M := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a, hsa, rfl⟩ := Finset.mem_image.mp hz
      have ⟨ha0, han⟩ := hN a
      have ⟨hl, hr⟩ := lastMultiple_bounds (k+N) a.val (by omega)
      have hd := lastMultiple_dvd (k+N) a.val
      rw [Finset.mem_product]
      dsimp only [pair]
      exact ⟨Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega) hd, hl⟩,
        Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega)
          (dvd_add hd (dvd_refl _)), hr, by omega⟩⟩
    · rw [Finset.card_product, Finset.card_image_of_injective _ (pairinj _), hl2, hm5, hs10]
  have sat (u v : ℕ) (hu : u ∈ L) (hv : v ∈ M) :
      ∃ a ∈ s, a.val = v-u ∧ a.val ∣ u ∧ a.val ∣ v := by
    have hp : (u,v) ∈ s.image (pair (k+N)) := by
      rw [himage]
      exact Finset.mem_product.mpr ⟨hu,hv⟩
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hp
    have hfirst := congrArg Prod.fst he
    have hsecond := congrArg Prod.snd he
    simp only [pair] at hfirst hsecond
    have hd := lastMultiple_dvd (k+N) a.val
    refine ⟨a,ha,by omega,?_,?_⟩
    · rw [← hfirst]
      exact hd
    · rw [← hsecond]
      exact dvd_add hd (dvd_refl _)
  let l := L.orderEmbOfFin hl2
  let m := M.orderEmbOfFin hm5
  let r := R.orderEmbOfFin hr2
  have lmem (i : Fin 2) : l i ∈ L := Finset.orderEmbOfFin_mem L hl2 i
  have mmem (i : Fin 5) : m i ∈ M := Finset.orderEmbOfFin_mem M hm5 i
  have rmem (i : Fin 2) : r i ∈ R := Finset.orderEmbOfFin_mem R hr2 i
  have Gbound {z : ℕ} (hz : z ∈ G) : k < z ∧ z < k+3*N := by
    obtain ⟨a,_,h⟩ := Finset.mem_biUnion.mp hz
    change z ∈ (Finset.Ioo k (k+3*N)).filter (fun b => a.val ∣ b) at h
    exact Finset.mem_Ioo.mp (Finset.mem_filter.mp h).1
  have Lbound {z : ℕ} (hz : z ∈ L) : z ≤ k+N :=
    (Finset.mem_filter.mp hz).2
  have Mbound {z : ℕ} (hz : z ∈ M) : k+N < z ∧ z ≤ k+2*N :=
    (Finset.mem_filter.mp hz).2
  have Rbound {z : ℕ} (hz : z ∈ R) : k+2*N < z :=
    (Finset.mem_filter.mp hz).2
  have hll : l 0 < l 1 := l.strictMono (by decide)
  have hlm : l 1 < m 0 := by
    have h := Lbound (lmem 1)
    have h' := Mbound (mmem 0)
    omega
  have hm01 : m 0 < m 1 := m.strictMono (by decide)
  have hm12 : m 1 < m 2 := m.strictMono (by decide)
  have hm23 : m 2 < m 3 := m.strictMono (by decide)
  have hm34 : m 3 < m 4 := m.strictMono (by decide)
  have hmr : m 4 < r 0 := by
    have h := Mbound (mmem 4)
    have h' := Rbound (rmem 0)
    omega
  have hrr : r 0 < r 1 := r.strictMono (by decide)
  -- An actual saturated pair supplies a divisor, not just a gap.
  have next {u v : ℕ} (hu : u ∈ L) (hv : v ∈ M) : 2*v-u ∈ G := by
    obtain ⟨a,has,hae,_,hdv⟩ := sat u v hu hv
    have hab := hN a
    have hu' := Lbound hu
    have hv' := Mbound hv
    have hvg := Gbound (Finset.mem_filter.mp hv).1
    have hlt : 2*v-u < k+3*N := by
      by_contra! he
      have he1 : v = k+2*N := by omega
      have he2 : u = k+N := by omega
      have hl1 := Lbound (lmem 1)
      obtain ⟨b,_,hbe,_,_⟩ := sat (l 0) v (lmem 0) hv
      have hb := hN b
      omega
    have hz : 2*v-u = v+a.val := by omega
    rw [hz]
    exact memG has (by omega) (by omega) (dvd_add hdv (dvd_refl _))
  have shapeG (z : ℕ) (hz : z ∈ G) :
      Erdos650Ten.Nine (l 0) (l 1) (m 0) (m 1) (m 2) (m 3) (m 4) (r 0) (r 1) z := by
    have h : z ∈ L ∪ M ∪ R := by rw [heq]; exact hz
    simp only [Finset.mem_union] at h
    unfold Erdos650Ten.Nine
    rcases h with (h|h)|h
    · have h' : z ∈ Set.range l := by
        change z ∈ Set.range (L.orderEmbOfFin hl2)
        rw [Finset.range_orderEmbOfFin]
        exact h
      obtain ⟨i,hi⟩ := h'
      fin_cases i <;> first | exact Or.inl hi.symm | exact Or.inr (Or.inl hi.symm)
    · have h' : z ∈ Set.range m := by
        change z ∈ Set.range (M.orderEmbOfFin hm5)
        rw [Finset.range_orderEmbOfFin]
        exact h
      obtain ⟨i,hi⟩ := h'
      fin_cases i <;> first
        | exact Or.inr (Or.inr (Or.inl hi.symm))
        | exact Or.inr (Or.inr (Or.inr (Or.inl hi.symm)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm))))))
    · have h' : z ∈ Set.range r := by
        change z ∈ Set.range (R.orderEmbOfFin hr2)
        rw [Finset.range_orderEmbOfFin]
        exact h
      obtain ⟨i,hi⟩ := h'
      fin_cases i <;> first
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi.symm)))))))
  have htop : r 0 = 2*m 4-l 1 := by
    have ht1 := shapeG _ (next (lmem 1) (mmem 4))
    have ht2 := shapeG _ (next (lmem 0) (mmem 4))
    unfold Erdos650Ten.Nine at ht1 ht2
    omega
  have hd0 := shapeG _ (next (lmem 1) (mmem 0))
  have hd1 := shapeG _ (next (lmem 1) (mmem 1))
  have hd2 := shapeG _ (next (lmem 1) (mmem 2))
  have hd3 := shapeG _ (next (lmem 1) (mmem 3))
  have e3 : 2*m 3-l 1=m 4 := by
    have hh := hd3
    unfold Erdos650Ten.Nine at hh
    omega
  have e2 : 2*m 2-l 1=m 3 := by
    have hh := hd2
    unfold Erdos650Ten.Nine at hh
    omega
  have e1 : 2*m 1-l 1=m 2 := by
    have hh := hd1
    unfold Erdos650Ten.Nine at hh
    omega
  have e0 : 2*m 0-l 1=m 1 := by
    have hh := hd0
    unfold Erdos650Ten.Nine at hh
    omega
  -- The intermediate multiple is forced by the exact divisor from saturation.
  obtain ⟨a,has,hae,_,hdv⟩ := sat (l 1) (m 0) (lmem 1) (mmem 0)
  have hm0 := Gbound (Finset.mem_filter.mp (mmem 0)).1
  have hm2 := Gbound (Finset.mem_filter.mp (mmem 2)).1
  have hz : l 1+3*(m 0-l 1) = m 0+a.val+a.val := by omega
  have hzmem : l 1+3*(m 0-l 1) ∈ G := by
    rw [hz]
    exact memG has (by omega) (by omega)
      (dvd_add (dvd_add hdv (dvd_refl _)) (dvd_refl _))
  exact Erdos650Ten.saturated_impossible (l 0) (l 1) (m 0) (m 1) (m 2)
    (m 3) (m 4) (r 0) (r 1) hll hlm hm01 hm12 hm23 hm34 hmr hrr htop
    hd0 hd1 hd2 hd3 (shapeG _ hzmem)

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

#print axioms integer_matching
#print axioms fScale_three_ten
end Erdos650

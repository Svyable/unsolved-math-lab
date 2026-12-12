import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import TenCore

/-!
# Ten matches in an open interval of length 3N

Independent extension of Erdos650Nine.lean from lab PR #99. The proof uses
separate Hall cut capacities and the saturated-column core in TenCore.
No code from the classical 2N port is imported.
-/

set_option maxHeartbeats 2000000

namespace Erdos650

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
  have pairmem : ∀ a ∈ s, pair (k+N) a ∈ L ×ˢ M := by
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
    exact Finset.card_le_card_of_injOn (pair (k+N)) pairmem (pairinj _).injOn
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
  by_contra! hfail
  change G.card < s.card at hfail
  obtain ⟨hs10, hM5, hL2, hR2⟩ := Erdos650Ten.unique_deficiency
    s.card M.card L.card R.card (hcard.trans hA) (by omega)
      (by simpa [Nat.mul_comm] using h₁) (by omega)
  let l := L.orderEmbOfFin hL2
  let m := M.orderEmbOfFin hM5
  let r := R.orderEmbOfFin hR2
  have hli (i : Fin 2) : l i ∈ L := Finset.orderEmbOfFin_mem L hL2 i
  have hmi (i : Fin 5) : m i ∈ M := Finset.orderEmbOfFin_mem M hM5 i
  have hri (i : Fin 2) : r i ∈ R := Finset.orderEmbOfFin_mem R hR2 i
  have hLmem {z : ℕ} (hz : z ∈ L) : z = l 0 ∨ z = l 1 := by
    obtain ⟨i, hi⟩ := (L.orderIsoOfFin hL2).surjective ⟨z, hz⟩
    have hv : l i = z := congrArg Subtype.val hi
    have hic : i = 0 ∨ i = 1 := by omega
    rcases hic with rfl | rfl <;> omega
  have hMmem {z : ℕ} (hz : z ∈ M) :
      z = m 0 ∨ z = m 1 ∨ z = m 2 ∨ z = m 3 ∨ z = m 4 := by
    obtain ⟨i, hi⟩ := (M.orderIsoOfFin hM5).surjective ⟨z, hz⟩
    have hv : m i = z := congrArg Subtype.val hi
    have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hic with rfl | rfl | rfl | rfl | rfl <;> omega
  have hRmem {z : ℕ} (hz : z ∈ R) : z = r 0 ∨ z = r 1 := by
    obtain ⟨i, hi⟩ := (R.orderIsoOfFin hR2).surjective ⟨z, hz⟩
    have hv : r i = z := congrArg Subtype.val hi
    have hic : i = 0 ∨ i = 1 := by omega
    rcases hic with rfl | rfl <;> omega
  have hNine {z : ℕ} (hz : z ∈ G) :
      Erdos650Ten.Nine (l 0) (l 1) (m 0) (m 1) (m 2) (m 3) (m 4) (r 0) (r 1) z := by
    have hz' : z ∈ L ∪ M ∪ R := heq.symm ▸ hz
    simp only [Finset.mem_union] at hz'
    unfold Erdos650Ten.Nine
    rcases hz' with (h | h) | h
    · have := hLmem h; omega
    · have := hMmem h; omega
    · have := hRmem h; omega
  have h₁₂ : l 0 < l 1 := l.strictMono (by decide)
  have h₂₃ : l 1 < m 0 := by
    have h := (Finset.mem_filter.mp (hli 1)).2
    have h' := (Finset.mem_filter.mp (hmi 0)).2.1
    omega
  have h₃₄ : m 0 < m 1 := m.strictMono (by decide)
  have h₄₅ : m 1 < m 2 := m.strictMono (by decide)
  have h₅₆ : m 2 < m 3 := m.strictMono (by decide)
  have h₆₇ : m 3 < m 4 := m.strictMono (by decide)
  have h₇₈ : m 4 < r 0 := by
    have h := (Finset.mem_filter.mp (hmi 4)).2.2
    have h' := (Finset.mem_filter.mp (hri 0)).2
    omega
  have h₈₉ : r 0 < r 1 := r.strictMono (by decide)
  have hsurj : s.image (pair (k+N)) = L ×ˢ M := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr pairmem
    · rw [Finset.card_image_of_injective _ (pairinj _), Finset.card_product,
        hs10, hL2, hM5]
  have hsaturated {w z : ℕ} (hw : w ∈ L) (hz : z ∈ M) :
      ∃ a ∈ s, w + a.val = z ∧ a.val ∣ w := by
    have hp : (w,z) ∈ s.image (pair (k+N)) := by
      rw [hsurj]
      exact Finset.mem_product.mpr ⟨hw,hz⟩
    obtain ⟨a, has, hpair⟩ := Finset.mem_image.mp hp
    have hfst := congrArg Prod.fst hpair
    have hsnd := congrArg Prod.snd hpair
    simp only [pair] at hfst hsnd
    refine ⟨a,has,?_,?_⟩
    · omega
    · rw [← hfst]
      exact lastMultiple_dvd _ _
  have hMstrict {z : ℕ} (hz : z ∈ M) : z < k+2*N := by
    obtain ⟨a, _, hsum, _⟩ := hsaturated (hli 0) hz
    have hbound := (hN a).2
    have hleft := (Finset.mem_filter.mp (hli 1)).2
    omega
  have hnext {w z : ℕ} (hw : w ∈ L) (hz : z ∈ M) : 2*z-w ∈ G := by
    obtain ⟨a, has, hsum, hdvd⟩ := hsaturated hw hz
    have hzlow := (Finset.mem_filter.mp hz).2.1
    have hzup := hMstrict hz
    have hbound := hN a
    have he : 2*z-w = w+2*a.val := by omega
    rw [he]
    exact memG has (by omega) (by omega) (dvd_add hdvd (dvd_mul_left _ _))
  have htop : r 0 = 2*m 4-l 1 := by
    have ha := hNine (hnext (hli 1) (hmi 4))
    have hb := hNine (hnext (hli 0) (hmi 4))
    unfold Erdos650Ten.Nine at ha hb
    omega
  have ha := hNine (hnext (hli 1) (hmi 0))
  have hb := hNine (hnext (hli 1) (hmi 1))
  have hc := hNine (hnext (hli 1) (hmi 2))
  have hd := hNine (hnext (hli 1) (hmi 3))
  have e₄ : 2*m 3-l 1=m 4 := by
    unfold Erdos650Ten.Nine at hd
    omega
  have e₃ : 2*m 2-l 1=m 3 := by
    unfold Erdos650Ten.Nine at hc
    omega
  have e₂ : 2*m 1-l 1=m 2 := by
    unfold Erdos650Ten.Nine at hb
    omega
  have e₁ : 2*m 0-l 1=m 1 := by
    unfold Erdos650Ten.Nine at ha
    omega
  have hinter : l 1+3*(m 0-l 1) ∈ G := by
    obtain ⟨a,has,hsum,hdvd⟩ := hsaturated (hli 1) (hmi 0)
    have he : m 0-l 1=a.val := by omega
    have hlo := (Finset.mem_filter.mp (hmi 1)).2.1
    have hhi := (Finset.mem_filter.mp (hmi 2)).2.2
    apply memG has
    · omega
    · have : 0 < N := by have := hN a; omega
      omega
    · rw [he]
      exact dvd_add hdvd (dvd_mul_left _ _)
  exact Erdos650Ten.saturated_impossible _ _ _ _ _ _ _ _ _
    h₁₂ h₂₃ h₃₄ h₄₅ h₅₆ h₆₇ h₇₈ h₈₉ htop ha hb hc hd (hNine hinter)

theorem matching_of_card_le_ten (m : ℕ) (hm : m ≤ 10) :
    ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x →
        HasMatching A x (3 * (N : ℝ)) m := by
    intro N A hA hb x hx
    classical
    let k := ⌊x⌋₊
    obtain ⟨f, hfi, hf⟩ := integer_matching A N k (hA.le.trans hm) hb
    let e : Fin m ≃ (↑A : Set ℕ) :=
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

theorem fScale_three_eq_of_le_ten (m : ℕ) (hm : m ≤ 10) : fScale 3 m = m := by
  have hvalid := matching_of_card_le_ten m hm
  have hupper (r : ℕ) (hr : ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (3 * (N : ℝ)) r) : r ≤ m := by
    let A : Finset ℕ := Finset.Icc 1 m
    have hA : A.card = m := by simp [A]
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

theorem fScale_three_ten : fScale 3 10 = 10 :=
  fScale_three_eq_of_le_ten 10 (by decide)

#print axioms integer_matching
#print axioms matching_of_card_le_ten
#print axioms fScale_three_eq_of_le_ten
#print axioms fScale_three_ten
end Erdos650

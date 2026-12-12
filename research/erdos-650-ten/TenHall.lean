import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import TenCore

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Erdos650TenHall
open Erdos650Ten

def neighbors (b N a : ℕ) : Finset ℕ :=
  (Finset.range (b+3*N)).filter (fun z => b<z ∧ a∣z)

theorem mem_neighbors {b N a z : ℕ} :
    z ∈ neighbors b N a ↔ (b<z ∧ z<b+3*N) ∧ a∣z := by
  simp only [neighbors, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,
    fun h => ⟨h.1.2,h.1.1,h.2⟩⟩

/-- All Hall subsets of size at most ten in the INTEGER open window.
    The ordered enumerations are of the actual neighbor carriers. -/
theorem hall_integer_ten {b N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (S : Finset A) (hs : S.card ≤ 10) :
    S.card ≤ (S.biUnion fun a => neighbors b N a.val).card := by
  classical
  let G := S.biUnion fun a => neighbors b N a.val
  let L := G.filter (fun z => z≤b+N)
  let O := G.filter (fun z => b+N<z)
  let M := G.filter (fun z => b+N<z ∧ z≤b+2*N)
  let R := G.filter (fun z => b+2*N<z)
  let S' := S.filter (fun a => a.val<N)
  let T := S.filter (fun a => ¬ a.val<N)
  have ha (a : A) : 0<a.val ∧ a.val≤N := by
    have hh := Finset.mem_Icc.mp (hA a.property)
    omega
  have hg (a : A) (haS : a ∈ S) (z : ℕ)
      (hlo : b<z) (hhi : z<b+3*N) (hd : a.val∣z) : z∈G :=
    Finset.mem_biUnion.mpr ⟨a,haS,mem_neighbors.mpr ⟨⟨hlo,hhi⟩,hd⟩⟩
  have hgb {z : ℕ} (hz : z∈G) : b<z ∧ z<b+3*N := by
    obtain ⟨a,_,hm⟩ := Finset.mem_biUnion.mp hz
    exact (mem_neighbors.mp hm).1
  have hpart₁ : L.card+O.card=G.card := by
    simpa [L,O,not_le] using
      (Finset.card_filter_add_card_filter_not (s := G) (fun z => z≤b+N))
  have hMeq : O.filter (fun z => z≤b+2*N)=M := by
    ext z
    simp only [O,M,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩
  have hReq : O.filter (fun z => ¬ z≤b+2*N)=R := by
    ext z
    simp only [O,R,Finset.mem_filter,not_le]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  have hpart₂ : M.card+R.card=O.card := by
    rw [← hMeq,← hReq]
    exact Finset.card_filter_add_card_filter_not _
  have hpart : L.card+M.card+R.card=G.card := by omega
  let F (a : A) : ℕ × ℕ :=
    (floorCross (b+N) a.val,floorCross (b+N) a.val+a.val)
  let H (a : A) : ℕ × ℕ :=
    (floorCross (b+2*N) a.val,floorCross (b+2*N) a.val+a.val)
  have hFinj : Function.Injective F := by
    intro a a' he
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    change floorCross (b+N) a.val=floorCross (b+N) a'.val at he₁
    change floorCross (b+N) a.val+a.val=floorCross (b+N) a'.val+a'.val at he₂
    exact Subtype.ext (by omega)
  have hHinj : Function.Injective H := by
    intro a a' he
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    change floorCross (b+2*N) a.val=floorCross (b+2*N) a'.val at he₁
    change floorCross (b+2*N) a.val+a.val=floorCross (b+2*N) a'.val+a'.val at he₂
    exact Subtype.ext (by omega)
  have hFsub : S.image F ⊆ L ×ˢ M := by
    intro z hz
    obtain ⟨a,haS,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hd,he,hlo,hl,hm,hhi⟩ := first_cut_transport b N a.val (ha a).1 (ha a).2
    have hN : 0<N := by have := ha a; omega
    apply Finset.mem_product.mpr
    change floorCross (b+N) a.val∈L ∧ (floorCross (b+N) a.val+a.val)∈M
    exact ⟨Finset.mem_filter.mpr ⟨hg a haS _ hlo (by omega) hd,hl⟩,
      Finset.mem_filter.mpr ⟨hg a haS _ (by omega) (by omega) he,hm,hhi⟩⟩
  have hHsub : S'.image H ⊆ M ×ˢ R := by
    intro z hz
    obtain ⟨a,haS,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨haS',haN⟩ := Finset.mem_filter.mp haS
    obtain ⟨hd,he,hlo,hl,hm,hhi⟩ := second_cut_transport b N a.val (ha a).1 haN
    apply Finset.mem_product.mpr
    change floorCross (b+2*N) a.val∈M ∧ (floorCross (b+2*N) a.val+a.val)∈R
    exact ⟨Finset.mem_filter.mpr ⟨hg a haS' _ (by omega) (by omega) hd,hlo,hl⟩,
      Finset.mem_filter.mpr ⟨hg a haS' _ (by omega) hhi he,hm⟩⟩
  have hFcard : (S.image F).card=S.card := Finset.card_image_of_injective _ hFinj
  have hHcard : (S'.image H).card=S'.card := Finset.card_image_of_injective _ hHinj
  have hleft := Finset.card_le_card hFsub
  rw [hFcard,Finset.card_product] at hleft
  have hright := Finset.card_le_card hHsub
  rw [hHcard,Finset.card_product] at hright
  have hT : T.card≤1 := by
    have hle : T.card ≤ ({N} : Finset ℕ).card := by
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro a hat
        have hh := (Finset.mem_filter.mp (show a∈T from hat)).2
        have he := (ha a).2
        change a.val ∈ ({N} : Finset ℕ)
        simp only [Finset.mem_singleton]
        omega
      · intro a _ a' _ he
        exact Subtype.ext he
    simpa using hle
  have hSpart : S'.card+T.card=S.card := Finset.card_filter_add_card_filter_not _
  have hright' : S.card≤M.card*R.card+1 := by omega
  change S.card≤G.card
  by_contra hn
  have hleft' : S.card≤M.card*L.card := by simpa [Nat.mul_comm] using hleft
  obtain ⟨hSc,hMc,hLc,hRc⟩ :=
    unique_deficiency S.card M.card L.card R.card hs (by omega) hleft' hright'
  have hsurj : S.image F = L ×ˢ M := by
    apply Finset.eq_of_subset_of_card_le hFsub
    rw [Finset.card_product,hLc,hMc,hFcard,hSc]
  let l := L.orderEmbOfFin hLc
  let m := M.orderEmbOfFin hMc
  let r := R.orderEmbOfFin hRc
  have hlmem (i : Fin 2) : l i∈L := Finset.orderEmbOfFin_mem L hLc i
  have hmmem (i : Fin 5) : m i∈M := Finset.orderEmbOfFin_mem M hMc i
  have hrmem (i : Fin 2) : r i∈R := Finset.orderEmbOfFin_mem R hRc i
  have hl0 := Finset.mem_filter.mp (hlmem 0)
  have hl1 := Finset.mem_filter.mp (hlmem 1)
  have hm0 := Finset.mem_filter.mp (hmmem 0)
  have hm4 := Finset.mem_filter.mp (hmmem 4)
  have hr0 := Finset.mem_filter.mp (hrmem 0)
  have hr1 := Finset.mem_filter.mp (hrmem 1)
  have hgrid : ∀ w t : ℕ, (w=l 0 ∨ w=l 1) →
      (t=m 0 ∨ t=m 1 ∨ t=m 2 ∨ t=m 3 ∨ t=m 4) →
      ∃ a : ℕ, (∃ c : A, c∈S ∧ c.val=a) ∧ 0<a ∧ a≤N ∧ w+a=t ∧ a∣w := by
    intro w t hw ht
    have hwL : w∈L := by
      rcases hw with h|h <;> rw [h] <;> apply hlmem
    have htM : t∈M := by
      rcases ht with h|h|h|h|h <;> rw [h] <;> apply hmmem
    have hpair : (w,t)∈S.image F := by
      rw [hsurj]
      exact Finset.mem_product.mpr ⟨hwL,htM⟩
    obtain ⟨a,haS,he⟩ := Finset.mem_image.mp hpair
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    change floorCross (b+N) a.val=w at he₁
    change floorCross (b+N) a.val+a.val=t at he₂
    have hd := (floorCross_spec (b+N) a.val (ha a).1).1
    rw [he₁] at hd
    exact ⟨a.val,⟨a,haS,rfl⟩,(ha a).1,(ha a).2,by omega,hd⟩
  have hcover (Q : Finset ℕ) {k : ℕ} (hQ : Q.card=k)
      {z : ℕ} (hz : z∈Q) : ∃ i : Fin k, Q.orderEmbOfFin hQ i=z := by
    change z ∈ Set.range (Q.orderEmbOfFin hQ)
    rw [Finset.range_orderEmbOfFin]
    exact hz
  have hclose : ∀ a z : ℕ, (∃ c : A, c∈S ∧ c.val=a) →
      a∣z → b<z → z<b+3*N →
      Nine (l 0) (l 1) (m 0) (m 1) (m 2) (m 3) (m 4) (r 0) (r 1) z := by
    rintro a z ⟨c,hc,he⟩ hd hlo hhi
    have hzG : z∈G := hg c hc z hlo hhi (he.symm ▸ hd)
    unfold Nine
    by_cases hzL : z≤b+N
    · have hz : z∈L := Finset.mem_filter.mpr ⟨hzG,hzL⟩
      obtain ⟨i,hi⟩ := hcover L hLc hz
      change l i=z at hi
      have hcase : i=0 ∨ i=1 := by omega
      rcases hcase with rfl|rfl <;> omega
    · by_cases hzM : z≤b+2*N
      · have hz : z∈M := Finset.mem_filter.mpr ⟨hzG,by omega,hzM⟩
        obtain ⟨i,hi⟩ := hcover M hMc hz
        change m i=z at hi
        have hcase : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
        rcases hcase with rfl|rfl|rfl|rfl|rfl <;> omega
      · have hz : z∈R := Finset.mem_filter.mpr ⟨hzG,by omega⟩
        obtain ⟨i,hi⟩ := hcover R hRc hz
        change r i=z at hi
        have hcase : i=0 ∨ i=1 := by omega
        rcases hcase with rfl|rfl <;> omega
  exact saturated_grid_impossible b N (l 0) (l 1) (m 0) (m 1) (m 2)
    (m 3) (m 4) (r 0) (r 1) (fun a => ∃ c : A, c∈S ∧ c.val=a)
    (l.strictMono (by decide : (0 : Fin 2)<1)) (by omega)
    (m.strictMono (by decide : (0 : Fin 5)<1))
    (m.strictMono (by decide : (1 : Fin 5)<2))
    (m.strictMono (by decide : (2 : Fin 5)<3))
    (m.strictMono (by decide : (3 : Fin 5)<4))
    (by omega) (r.strictMono (by decide : (0 : Fin 2)<1))
    (hgb hl0.1).1 hl1.2 hm0.2.1 hm4.2.2 hr0.2 (hgb hr1.1).2
    hgrid hclose

/-- Exact real-x statement as in the length-three research definition.
    Integer subwindow is only used for the proof, not in this statement. -/
def Good (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.card=m →
  ∀ x : ℝ, 1≤x →
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i∈A) ∧
    (∀ i, (b i : ℝ) ∈ Set.Ioo x (x+3*(N : ℝ))) ∧
    (∀ i, a i∣b i)

noncomputable def f3 (m : ℕ) : ℕ := sSup {r : ℕ | Good m r}

theorem good_le {m r : ℕ} (h : Good m r) : r≤m := by
  classical
  obtain ⟨a,_b,ha,_,hm,_,_⟩ :=
    h m (Finset.Icc 1 m) (by rfl) (by simp) 1 (by norm_num)
  let a' : Fin r → (Finset.Icc 1 m : Finset ℕ) := fun i => ⟨a i,hm i⟩
  have ha' : Function.Injective a' := fun i j hij => ha (congrArg Subtype.val hij)
  simpa using Fintype.card_le_of_injective a' ha'

theorem good_of_le_ten (m : ℕ) (hm : m≤10) : Good m m := by
  classical
  intro N A hA hcard x hx
  let b := ⌊x⌋₊
  let t : A → Finset ℕ := fun a => neighbors b N a.val
  have hh : ∀ S : Finset A, S.card≤(S.biUnion t).card := by
    intro S
    have hS : S.card≤m := by
      calc
        S.card≤(Finset.univ : Finset A).card :=
          Finset.card_le_card (Finset.subset_univ S)
        _=m := by simpa using hcard
    exact hall_integer_ten hA S (le_trans hS hm)
  obtain ⟨f,hf,hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hh
  let e : Fin m ≃ A :=
    (Fintype.equivFinOfCardEq (by simpa using hcard : Fintype.card A=m)).symm
  refine ⟨fun i => (e i).val,fun i => f (e i),?_,hf.comp e.injective,
    fun i => (e i).property,?_,?_⟩
  · intro i j he
    exact e.injective (Subtype.ext he)
  · intro i
    have hz := (mem_neighbors.mp (hmem (e i))).1
    have hb0 : (b : ℝ)≤x := Nat.floor_le (by linarith)
    have hb1 : x<(b : ℝ)+1 := Nat.lt_floor_add_one x
    have hlow : (b : ℝ)+1≤(f (e i) : ℝ) := by
      exact_mod_cast (show b+1≤f (e i) by omega)
    have hhigh : (f (e i) : ℝ)<(b : ℝ)+3*(N : ℝ) := by
      exact_mod_cast hz.2
    exact ⟨by linarith,by linarith⟩
  · intro i
    exact (mem_neighbors.mp (hmem (e i))).2

theorem f3_eq_self_of_le_ten (m : ℕ) (hm : m≤10) : f3 m=m := by
  have hg := good_of_le_ten m hm
  unfold f3
  apply le_antisymm
  · apply csSup_le ⟨m,hg⟩
    intro r hr
    exact good_le hr
  · exact le_csSup ⟨m,fun r hr => good_le hr⟩ hg

theorem f3_ten : f3 10=10 := f3_eq_self_of_le_ten 10 (by decide)

#print axioms mem_neighbors
#print axioms hall_integer_ten
#print axioms good_le
#print axioms good_of_le_ten
#print axioms f3_eq_self_of_le_ten
#print axioms f3_ten
end Erdos650TenHall

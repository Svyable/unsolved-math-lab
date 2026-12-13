import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
set_option autoImplicit false
namespace MatchingGrid

/-- Place the largest of three positions in the first row that allows it. -/
def slot (a b : Bool) (i : Fin 3) : ℕ :=
  if i.val = 0 then (if a then 0 else 2)
  else if i.val = 1 then (if a then (if b then 1 else 2) else 0)
  else (if a && b then 2 else 1)

private theorem slot_injective (a b : Bool) : Function.Injective (slot a b) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;> simp [slot] at *

private theorem slot_le (d : Fin 3 → Bool) (hu : ∃ i, d i = false) (i : Fin 3) :
    slot (d 0) (d 1) i ≤ (if d i then 1 else 2) := by
  obtain ⟨j,hj⟩ := hu
  fin_cases i <;> fin_cases j <;> cases h0 : d 0 <;> cases h1 : d 1 <;>
    cases h2 : d 2 <;> simp_all [slot]

/-- A three-row label records which blocks lose their maximum. -/
def cap {r : ℕ} (d : Fin 3 → Fin r → Bool) (i : Fin 3) (j : Fin r) : ℕ :=
  3 * j.val + (if d i j then 1 else 2)

/-- A dominated packing consists of three ordered, globally disjoint rows. -/
def Packing {r : ℕ} (d : Fin 3 → Fin r → Bool) : Prop :=
  ∃ x : Fin 3 × Fin r → ℕ, Function.Injective x ∧
    (∀ i, StrictMono (fun j => x (i,j))) ∧ ∀ i j, x (i,j) ≤ cap d i j

theorem packing_of_uncovered {r : ℕ} (d : Fin 3 → Fin r → Bool)
    (h : ∀ j, ∃ i, d i j = false) : Packing d := by
  let t : Fin 3 × Fin r → ℕ := fun ij =>
    3 * ij.2.val + slot (d 0 ij.2) (d 1 ij.2) ij.1
  have ht (ij : Fin 3 × Fin r) :
      slot (d 0 ij.2) (d 1 ij.2) ij.1 ≤ (if d ij.1 ij.2 then 1 else 2) :=
    slot_le (fun i => d i ij.2) (h ij.2) ij.1
  have h2 (ij : Fin 3 × Fin r) :
      slot (d 0 ij.2) (d 1 ij.2) ij.1 ≤ 2 :=
    (ht ij).trans (by split <;> omega)
  refine ⟨t, ?_, ?_, fun i j => Nat.add_le_add_left (ht (i,j)) _⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ e
    change 3 * j.val + slot (d 0 j) (d 1 j) i =
      3 * j'.val + slot (d 0 j') (d 1 j') i' at e
    have ha := h2 (i,j)
    have hb := h2 (i',j')
    change slot (d 0 j) (d 1 j) i ≤ 2 at ha
    change slot (d 0 j') (d 1 j') i' ≤ 2 at hb
    have ej : j = j' := Fin.ext (by omega)
    subst j'
    have ei : i = i' := slot_injective (d 0 j) (d 1 j) (by omega)
    subst i'
    rfl
  · intro i j j' hj
    have ha := h2 (i,j)
    change slot (d 0 j) (d 1 j) i ≤ 2 at ha
    change j.val < j'.val at hj
    change 3 * j.val + slot (d 0 j) (d 1 j) i <
      3 * j'.val + slot (d 0 j') (d 1 j') i
    omega

theorem no_packing_of_common {r : ℕ} (d : Fin 3 → Fin r → Bool)
    (j : Fin r) (hj : ∀ i, d i j = true) : ¬ Packing d := by
  rintro ⟨x,hx,hm,hb⟩
  let incl : Fin (j.val + 1) → Fin r := fun q => ⟨q.val, by have := q.isLt; have := j.isLt; omega⟩
  have hi (q : Fin (j.val + 1)) : incl q ≤ j := by
    change q.val ≤ j.val
    have := q.isLt
    omega
  let into : Fin 3 × Fin (j.val + 1) → Fin (3*j.val+2) := fun iq =>
    ⟨x (iq.1,incl iq.2), by
      have hle := (hm iq.1).monotone (hi iq.2)
      have hc := hb iq.1 j
      simp [cap,hj iq.1] at hc
      omega⟩
  have hinj : Function.Injective into := by
    intro a b e
    have e' := hx (congrArg Fin.val e)
    refine Prod.ext (show a.1 = b.1 from congrArg (fun q : Fin 3 × Fin r => q.1) e') ?_
    apply Fin.ext
    exact congrArg (fun q : Fin 3 × Fin r => q.2.val) e'
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_prod,Fintype.card_fin] at hcard
  omega

theorem packing_iff {r : ℕ} (d : Fin 3 → Fin r → Bool) :
    Packing d ↔ ∀ j, ∃ i, d i j = false := by
  constructor
  · intro hp j
    by_contra! hn
    apply no_packing_of_common d j (fun i => by cases e : d i j <;> simp_all) hp
  · exact packing_of_uncovered d

/-- A family of decrement labels forbids a dominated triple exactly when every
three of its labels have a common decrement, with repetitions allowed. -/
theorem grid_matching_free_iff {r : ℕ} (F : (Fin r → Bool) → Prop) :
    (∀ d : Fin 3 → Fin r → Bool, (∀ i, F (d i)) → ¬ Packing d) ↔
    (∀ d : Fin 3 → Fin r → Bool, (∀ i, F (d i)) → ∃ j, ∀ i, d i j = true) := by
  constructor
  · intro h d hd
    by_contra! h'
    apply h d hd
    apply (packing_iff d).mpr
    intro j
    obtain ⟨i,hi⟩ := h' j
    exact ⟨i, by cases hval : d i j <;> simp_all⟩
  · rintro h d hd hp
    obtain ⟨j,hj⟩ := h d hd
    exact no_packing_of_common d j hj hp

open Finset

/-- Three selected labels have a common coordinate, also when they repeat. -/
def Threewise {r : ℕ} (F : Finset (Finset (Fin r))) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∃ x, x ∈ a ∧ x ∈ b ∧ x ∈ c

private def extensions {r : ℕ} (s : Finset (Fin r)) (k : ℕ) : Finset (Finset (Fin r)) :=
  (((univ : Finset (Fin r)) \ s).powersetCard (k - s.card)).image (· ∪ s)

private theorem mem_extensions {r k : ℕ} {s b : Finset (Fin r)}
    (h : s ⊆ b) (hb : b.card = k) : b ∈ extensions s k := by
  classical
  apply mem_image.mpr
  refine ⟨b \ s, mem_powersetCard.mpr ⟨?_, by rw [card_sdiff_of_subset h, hb]⟩,
    sdiff_union_of_subset h⟩
  intro x hx
  simpa using (mem_sdiff.mp hx).2

private theorem card_extensions {r k : ℕ} (s : Finset (Fin r)) :
    (extensions s k).card ≤ (r - s.card).choose (k - s.card) := by
  classical
  unfold extensions
  apply card_image_le.trans
  rw [card_powersetCard, card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin]

/-- A cardinal bound from a star-or-two-point-cover dichotomy. -/
theorem layer_bound {r k : ℕ} (F : Finset (Finset (Fin r)))
    (hcard : ∀ a ∈ F, a.card = k) (h3 : Threewise F) :
    F.card ≤ max ((r-1).choose (k-1)) ((k.choose 2) * (r-2).choose (k-2)) := by
  classical
  by_cases he : ∃ a ∈ F, ∃ b ∈ F, (a ∩ b).card = 1
  · obtain ⟨a,ha,b,hb,h⟩ := he
    obtain ⟨x,hx⟩ := card_eq_one.mp h
    have hs : F ⊆ extensions {x} k := by
      intro c hc
      obtain ⟨y,hya,hyb,hyc⟩ := h3 a ha b hb c hc
      have hy : y = x := by simpa [hx] using (mem_inter.mpr ⟨hya,hyb⟩ : y ∈ a ∩ b)
      exact mem_extensions (singleton_subset_iff.mpr (hy ▸ hyc)) (hcard c hc)
    calc
      F.card ≤ (extensions {x} k).card := card_le_card hs
      _ ≤ (r-1).choose (k-1) := by simpa using card_extensions (k := k) {x}
      _ ≤ _ := le_max_left _ _
  · by_cases hf : F.Nonempty
    · obtain ⟨a, ha⟩ := hf
      have hs : F ⊆ (a.powersetCard 2).biUnion (fun s => extensions s k) := by
        intro b hb
        obtain ⟨x, hxa,hxb,_⟩ := h3 a ha b hb b hb
        have hp : 0 < (a ∩ b).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hxa,hxb⟩⟩
        have hne : (a ∩ b).card ≠ 1 := fun e => he ⟨a,ha,b,hb,e⟩
        obtain ⟨s, hs, hs2⟩ := exists_subset_card_eq
          (show 2 ≤ (a ∩ b).card by omega)
        apply mem_biUnion.mpr
        refine ⟨s, mem_powersetCard.mpr ⟨?_,hs2⟩, mem_extensions ?_ (hcard b hb)⟩
        · intro y hy
          exact (mem_inter.mp (hs hy)).1
        · intro y hy
          exact (mem_inter.mp (hs hy)).2
      calc
        F.card ≤ ((a.powersetCard 2).biUnion (fun s => extensions s k)).card := card_le_card hs
        _ ≤ (a.powersetCard 2).card * (r-2).choose (k-2) := by
          apply card_biUnion_le_card_mul
          intro s hsp
          simpa [(mem_powersetCard.mp hsp).2] using card_extensions (k := k) s
        _ ≤ _ := by rw [card_powersetCard, hcard a ha]; exact le_max_right _ _
    · simp [not_nonempty_iff_eq_empty.mp hf]

theorem rank8_pairs (F : Finset (Finset (Fin 8)))
    (hcard : ∀ a ∈ F, a.card = 2) (h3 : Threewise F) : F.card ≤ 7 := by
  exact (layer_bound F hcard h3).trans (by decide)

theorem rank8_triples (F : Finset (Finset (Fin 8)))
    (hcard : ∀ a ∈ F, a.card = 3) (h3 : Threewise F) : F.card ≤ 21 := by
  exact (layer_bound F hcard h3).trans (by decide)


/-- Transfer the grid packing criterion to finite-set labels. -/
theorem threewise_of_noPacking {r : ℕ} (F : Finset (Finset (Fin r)))
    (hf : ∀ d : Fin 3 → Fin r → Bool,
      (∀ i, Finset.univ.filter (fun j => d i j = true) ∈ F) → ¬ Packing d) :
    Threewise F := by
  classical
  intro a ha b hb c hc
  let row : Fin 3 → Finset (Fin r) := fun i => if i.val = 0 then a else if i.val = 1 then b else c
  let d : Fin 3 → Fin r → Bool := fun i j => decide (j ∈ row i)
  have hr (i : Fin 3) : Finset.univ.filter (fun j => d i j = true) = row i := by
    ext j
    simp [d]
  have hm (i : Fin 3) : Finset.univ.filter (fun j => d i j = true) ∈ F := by
    rw [hr]
    fin_cases i <;> simpa [row]
  obtain ⟨j,hj⟩ :=
    (grid_matching_free_iff (fun e => Finset.univ.filter (fun j => e j = true) ∈ F)).mp hf d hm
  exact ⟨j, by simpa [d,row] using hj 0, by simpa [d,row] using hj 1, by simpa [d,row] using hj 2⟩

/-- Grid families with no dominated matching satisfy both rank-eight layer cuts. -/
theorem rank8_layer_cuts_of_noPacking (F : Finset (Finset (Fin 8)))
    (hf : ∀ d : Fin 3 → Fin 8 → Bool,
      (∀ i, Finset.univ.filter (fun j => d i j = true) ∈ F) → ¬ Packing d) :
    (F.filter (fun a => a.card = 2)).card ≤ 7 ∧
    (F.filter (fun a => a.card = 3)).card ≤ 21 := by
  have h3 := threewise_of_noPacking F hf
  have transfer (k : ℕ) : Threewise (F.filter (fun a => a.card = k)) := by
    intro a ha b hb c hc
    exact h3 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 c (mem_filter.mp hc).1
  exact ⟨rank8_pairs _ (fun _ ha => (mem_filter.mp ha).2) (transfer 2),
    rank8_triples _ (fun _ ha => (mem_filter.mp ha).2) (transfer 3)⟩

end MatchingGrid
#print axioms MatchingGrid.grid_matching_free_iff
#print axioms MatchingGrid.packing_iff
#print axioms MatchingGrid.rank8_pairs
#print axioms MatchingGrid.rank8_triples
#print axioms MatchingGrid.threewise_of_noPacking
#print axioms MatchingGrid.rank8_layer_cuts_of_noPacking

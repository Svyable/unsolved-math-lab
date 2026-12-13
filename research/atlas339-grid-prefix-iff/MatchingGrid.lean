import Mathlib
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

end MatchingGrid
#print axioms MatchingGrid.grid_matching_free_iff
#print axioms MatchingGrid.packing_iff

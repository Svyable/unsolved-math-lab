/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! Finite charging certificates. An embedding expresses the no-double-charge
obligation; it is not supplied by a search result or by a cardinality estimate. -/

namespace FiniteCharge

theorem capacity {Item Resource : Type*} [Fintype Item] [Fintype Resource]
    {slots : ℕ} (charge : Item ↪ Resource × Fin slots) :
    Fintype.card Item ≤ Fintype.card Resource * slots := by
  simpa using Fintype.card_le_of_injective charge charge.injective

theorem taggedCapacity {Group Mark Repeat : Type*}
    [Fintype Group] [Fintype Mark] [Fintype Repeat]
    {slots : ℕ} (charge : Group × Fin slots ↪ Mark ⊕ Repeat) :
    Fintype.card Group * slots ≤ Fintype.card Mark + Fintype.card Repeat := by
  simpa using Fintype.card_le_of_injective charge charge.injective

/-- The counting seam for odd-cycle witnesses. The concrete Sidon adapter
still has to construct both embeddings from actual insertion conflicts. -/
theorem cycleBudget {Cycle Mark Repeat : Type*}
    [Fintype Cycle] [Fintype Mark] [Fintype Repeat]
    (four : Cycle × Fin 4 ↪ Mark)
    (six : Cycle × Fin 6 ↪ Mark ⊕ Repeat) :
    Fintype.card Cycle * 4 ≤ Fintype.card Mark ∧
    Fintype.card Cycle * 6 ≤ Fintype.card Mark + Fintype.card Repeat := by
  constructor
  · simpa using Fintype.card_le_of_injective four four.injective
  · exact taggedCapacity six

/-- Drop the repeat tags for a proposed six-slot charge on just four marks:
no no-double-charge certificate can exist. -/
theorem rejectMissingTags : IsEmpty (Fin 6 ↪ Fin 4) := by
  constructor
  intro e
  have h := Fintype.card_le_of_injective e e.injective
  have h' : 6 ≤ 4 := by simpa using h
  omega

/-- Exact two-per-pair corollary for an already certified slot assignment.
Erdős #460 still needs its actual blocker-graph assignment. -/
theorem twoPerPair {Item Pair : Type*} [Fintype Item] [Fintype Pair]
    (charge : Item ↪ Pair × Fin 2) :
    Fintype.card Item ≤ Fintype.card Pair * 2 :=
  capacity charge

end FiniteCharge

#print axioms FiniteCharge.capacity
#print axioms FiniteCharge.taggedCapacity
#print axioms FiniteCharge.cycleBudget
#print axioms FiniteCharge.rejectMissingTags
#print axioms FiniteCharge.twoPerPair

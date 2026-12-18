/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import SidonDirectedShadow
import SidonOverlapCap

open Finset
namespace SidonDirectedShadow
variable {G : Type*} [DecidableEq G] [AddCommGroup G]

theorem symmetric_lower {D H : Finset G} (h : DiffUnique D)
    (hSym : ∀ a ∈ H, -a ∈ H) (x : G) :
    2 * (H ∩ forward D x).card ≤ (symmetric D H x).card + 2 := by
  have eq : (H ∩ forward D x).image (fun a => -a) = H ∩ backward D x := by
    ext g
    constructor
    · intro hg
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
      obtain ⟨hm,hf⟩ := mem_inter.mp hu
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
      exact mem_inter.mpr ⟨hSym _ hm, mem_image.mpr ⟨a,ha,neg_sub _ _ |>.symm⟩⟩
    · intro hg
      obtain ⟨hm,hb⟩ := mem_inter.mp hg
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      apply mem_image.mpr
      exact ⟨-(a-x), mem_inter.mpr ⟨hSym _ hm, mem_image.mpr ⟨a,ha,(neg_sub _ _).symm⟩⟩,neg_neg _⟩
  have eqc : (H ∩ backward D x).card = (H ∩ forward D x).card := by
    rw [← eq,card_image_of_injective _ neg_injective]
  have hsub : (H ∩ forward D x) ∩ (H ∩ backward D x) ⊆ forward D x ∩ backward D x := by
    intro a ha
    simp only [mem_inter] at ha ⊢
    exact ⟨ha.1.2,ha.2.2⟩
  have le := (card_le_card hsub).trans (forward_backward h x x)
  have hc := card_union_add_card_inter (H ∩ forward D x) (H ∩ backward D x)
  unfold symmetric
  omega

theorem symmetric_pair {D H : Finset G} (h : DiffUnique D)
    {x z : G} (hne : x ≠ z) :
    (symmetric D H x ∩ symmetric D H z).card ≤ 6 := by
  let A := forward D x ∩ forward D z
  let B := forward D x ∩ backward D z
  let C := forward D z ∩ backward D x
  let E := backward D x ∩ backward D z
  have sub : symmetric D H x ∩ symmetric D H z ⊆ (A ∪ B) ∪ (C ∪ E) := by
    intro a ha
    simp only [symmetric,mem_union,mem_inter,A,B,C,E] at ha ⊢
    tauto
  have le := card_le_card sub
  have u := card_union_le (A ∪ B) (C ∪ E)
  have u₁ := card_union_le A B
  have u₂ := card_union_le C E
  have a : A.card ≤ 1 := forward_forward h hne
  have b : B.card ≤ 2 := forward_backward h x z
  have c : C.card ≤ 2 := forward_backward h z x
  have e : E.card ≤ 1 := backward_backward h hne
  omega

/-- The directed-shadow cap applied to any nonempty collection of centers
whose forward shadows each contain at least `u` missing differences. -/
theorem symmetric_finite_cap {D H I : Finset G} (h : DiffUnique D)
    (hSym : ∀ a ∈ H, -a ∈ H) (u : ℕ) (hne : I.Nonempty)
    (hsize : ∀ x ∈ I, u ≤ (H ∩ forward D x).card) :
    let l := 2*u-2
    (I.card : ℝ) * ((l : ℝ)^2 - 6 * (H.card : ℝ)) ≤
      (H.card : ℝ) * ((l : ℝ)-6) := by
  dsimp
  apply finite_overlap_cap I H (symmetric D H) _ 6 hne
  · intro x hx a ha
    simp only [symmetric,mem_union,mem_inter] at ha
    tauto
  · intro x hx
    have := symmetric_lower h hSym x
    have := hsize x hx
    omega
  · intro x hx z hz ne
    exact symmetric_pair h ne

end SidonDirectedShadow

#print axioms SidonDirectedShadow.symmetric_lower
#print axioms SidonDirectedShadow.symmetric_pair
#print axioms SidonDirectedShadow.symmetric_finite_cap


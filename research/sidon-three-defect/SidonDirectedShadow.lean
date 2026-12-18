/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib

open Finset
namespace SidonDirectedShadow
variable {G : Type*} [DecidableEq G] [AddCommGroup G]

def DiffUnique (D : Finset G) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D,
    a ≠ b → a - b = c - d → a = c ∧ b = d

def forward (D : Finset G) (x : G) := D.image (fun a => x-a)
def backward (D : Finset G) (x : G) := D.image (fun a => a-x)
def symmetric (D H : Finset G) (x : G) :=
  (H ∩ forward D x) ∪ (H ∩ backward D x)

theorem sum_unique {D : Finset G} (h : DiffUnique D)
    {a b c d : G} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D)
    (eq : a+b=c+d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  by_cases e : a=c
  · left
    refine ⟨e, ?_⟩
    rw [e] at eq
    exact add_left_cancel eq
  · right
    obtain ⟨ad,cb⟩ := h _ ha _ hc _ hd _ hb e (by rw [sub_eq_sub_iff_add_eq_add]; simpa [add_comm] using eq)
    exact ⟨ad,cb.symm⟩

/-- Two forward translates share at most one point. -/
theorem forward_forward {D : Finset G} (h : DiffUnique D)
    {x z : G} (hne : x ≠ z) : ((forward D x) ∩ (forward D z)).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨hu₁,hu₂⟩ := mem_inter.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_inter.mp hv
  obtain ⟨a,ha,au⟩ := mem_image.mp hu₁
  obtain ⟨b,hb,bu⟩ := mem_image.mp hu₂
  obtain ⟨c,hc,cv⟩ := mem_image.mp hv₁
  obtain ⟨d,hd,dv⟩ := mem_image.mp hv₂
  have e : a-b=x-z := by rw [← au] at bu; exact (sub_eq_sub_iff_add_eq_add.mp bu) |> fun e' => sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using e')
  have f : c-d=x-z := by rw [← cv] at dv; exact (sub_eq_sub_iff_add_eq_add.mp dv) |> fun e' => sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using e')
  have ne : a ≠ b := by
    intro hab
    rw [hab,sub_self] at e
    exact hne (sub_eq_zero.mp e.symm)
  rw [← au, ← cv, (h _ ha _ hb _ hc _ hd ne (e.trans f.symm)).1]

theorem backward_backward {D : Finset G} (h : DiffUnique D)
    {x z : G} (hne : x ≠ z) : ((backward D x) ∩ (backward D z)).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  have aux (t : G) (ht : t ∈ backward D x ∩ backward D z) :
      -t ∈ forward D x ∩ forward D z := by
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ht
    obtain ⟨a,ha,e⟩ := mem_image.mp h₁
    obtain ⟨b,hb,f⟩ := mem_image.mp h₂
    exact mem_inter.mpr ⟨mem_image.mpr ⟨a,ha,by rw [← e,neg_sub]⟩,
      mem_image.mpr ⟨b,hb,by rw [← f,neg_sub]⟩⟩
  exact neg_injective (card_le_one.mp (forward_forward h hne) _ (aux _ hu) _ (aux _ hv))

/-- Forward and backward translates share at most two points. -/
theorem forward_backward {D : Finset G} (h : DiffUnique D)
    (x z : G) : ((forward D x) ∩ (backward D z)).card ≤ 2 := by
  classical
  let E := forward D x ∩ backward D z
  change E.card ≤ 2
  by_cases he : E.Nonempty
  · obtain ⟨u,hu⟩ := he
    obtain ⟨hu₁,hu₂⟩ := mem_inter.mp hu
    obtain ⟨a,ha,au⟩ := mem_image.mp hu₁
    obtain ⟨b,hb,bu⟩ := mem_image.mp hu₂
    have e : a+b=x+z := by rw [← au] at bu; exact sub_eq_sub_iff_add_eq_add.mp bu |> fun hh => by simpa [add_comm] using hh
    have sub : E ⊆ {x-a,x-b} := by
      intro v hv
      obtain ⟨hv₁,hv₂⟩ := mem_inter.mp hv
      obtain ⟨c,hc,cv⟩ := mem_image.mp hv₁
      obtain ⟨d,hd,dv⟩ := mem_image.mp hv₂
      have f : c+d=x+z := by rw [← cv] at dv; exact sub_eq_sub_iff_add_eq_add.mp dv |> fun hh => by simpa [add_comm] using hh
      rcases sum_unique h ha hb hc hd (e.trans f.symm) with ⟨ac,_⟩ | ⟨_,bc⟩
      · simp [← cv, ac]
      · simp [← cv, bc]
    exact (card_le_card sub).trans (card_insert_le ..)
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    decide

end SidonDirectedShadow

#print axioms SidonDirectedShadow.forward_forward
#print axioms SidonDirectedShadow.backward_backward
#print axioms SidonDirectedShadow.forward_backward


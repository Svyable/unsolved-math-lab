/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import SidonSymmetricCap

open Finset
namespace SidonDirectedShadow
variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]

/-- Nonzero group elements which have no ordered-difference representation. -/
noncomputable def missing (D : Finset G) : Finset G := by
  classical
  exact univ.filter (fun p => p ≠ 0 ∧ ¬ ∃ a ∈ D, ∃ b ∈ D, a-b=p)

theorem missing_neg_closed (D : Finset G) (p : G) (hp : p ∈ missing D) :
    -p ∈ missing D := by
  classical
  simp only [missing,mem_filter,mem_univ,true_and] at hp ⊢
  refine ⟨neg_ne_zero.mpr hp.1, ?_⟩
  rintro ⟨a,ha,b,hb,eq⟩
  exact hp.2 ⟨b,hb,a,ha,by rw [← neg_sub,eq,neg_neg]⟩

private noncomputable def leftRole (D : Finset G) (x y : G) : Finset G := by
  classical
  exact D.filter fun a => ∃ b ∈ D, y-b=x-a

private noncomputable def rightRole (D : Finset G) (x y : G) : Finset G := by
  classical
  exact D.filter fun a => ∃ b ∈ D, b-y=x-a

omit [Fintype G] in
private theorem leftRole_card {D : Finset G} (h : DiffUnique D) {x y : G}
    (hne : y ≠ x) : (leftRole D x y).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro a ha c hc
  obtain ⟨ha, b,hb,e⟩ := mem_filter.mp ha
  obtain ⟨hc, d,hd,f⟩ := mem_filter.mp hc
  have e' : b-a=y-x := by
    rw [sub_eq_sub_iff_add_eq_add] at e ⊢
    simpa [add_comm] using e.symm
  have f' : d-c=y-x := by
    rw [sub_eq_sub_iff_add_eq_add] at f ⊢
    simpa [add_comm] using f.symm
  have ne : b ≠ a := by
    intro k
    rw [k,sub_self] at e'
    exact hne (sub_eq_zero.mp e'.symm)
  exact (h b hb a ha d hd c hc ne (e'.trans f'.symm)).2

omit [Fintype G] in
private theorem rightRole_card {D : Finset G} (h : DiffUnique D) (x y : G) :
    (rightRole D x y).card ≤ 2 := by
  classical
  by_cases hr : (rightRole D x y).Nonempty
  · obtain ⟨a,ha⟩ := hr
    obtain ⟨ha, b,hb,e⟩ := mem_filter.mp ha
    have e' : a+b=x+y := by
      rw [sub_eq_sub_iff_add_eq_add] at e
      simpa [add_comm] using e
    have sub : (rightRole D x y) ⊆ {a,b} := by
      intro c hc
      obtain ⟨hc, d,hd,f⟩ := mem_filter.mp hc
      have f' : c+d=x+y := by
        rw [sub_eq_sub_iff_add_eq_add] at f
        simpa [add_comm] using f
      rcases sum_unique h ha hb hc hd (e'.trans f'.symm) with ⟨ac,_⟩ | ⟨_,bc⟩
      · simp [← ac]
      · simp [← bc]
    exact (card_le_card sub).trans (card_insert_le ..)
  · rw [not_nonempty_iff_eq_empty.mp hr,card_empty]
    decide

/-- One deleted mark pays for at most four collisions in the forward shadow:
one own offset, one in the minuend role and two in the subtrahend role. -/
theorem forward_repair_coverage {D B : Finset G} (h : DiffUnique D) (hB : B ⊆ D)
    {x : G} (hx : x ∉ D) (repair : DiffUnique (insert x (D \ B))) :
    D.card ≤ (missing D ∩ forward D x).card + 4*B.card := by
  classical
  let Good := D.filter fun a => x-a ∈ missing D
  let Bad := D.filter fun a => x-a ∉ missing D
  let L := B.biUnion (leftRole D x)
  let R := B.biUnion (rightRole D x)
  have lcap : L.card ≤ B.card := by
    simpa only [one_mul,mul_one] using
      (card_biUnion_le_card_mul B (leftRole D x) 1
        (fun y hy => leftRole_card h (fun he => hx (he ▸ hB hy))))
  have rcap : R.card ≤ B.card * 2 :=
    card_biUnion_le_card_mul B (rightRole D x) 2 (fun y _ => rightRole_card h x y)
  have badsub : Bad ⊆ (B ∪ L) ∪ R := by
    intro a ha
    obtain ⟨ha,hn⟩ := mem_filter.mp ha
    by_cases haB : a ∈ B
    · exact mem_union_left _ (mem_union_left _ haB)
    have nz : x-a ≠ 0 := fun eq => hx ((sub_eq_zero.mp eq).symm ▸ ha)
    have ex : ∃ b ∈ D, ∃ c ∈ D, b-c=x-a := by
      by_contra! no
      exact hn (mem_filter.mpr ⟨mem_univ _,nz,by push Not; exact no⟩)
    obtain ⟨b,hb,c,hc,eq⟩ := ex
    by_cases hbB : b ∈ B
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨b,hbB,mem_filter.mpr ⟨ha,c,hc,eq⟩⟩))
    by_cases hcB : c ∈ B
    · exact mem_union_right _ (mem_biUnion.mpr ⟨c,hcB,mem_filter.mpr ⟨ha,b,hb,eq⟩⟩)
    have neq : x ≠ a := fun he => hx (he.symm ▸ ha)
    have z := repair _ (mem_insert_self _ _) _
      (mem_insert_of_mem (mem_sdiff.mpr ⟨ha,haB⟩)) _
      (mem_insert_of_mem (mem_sdiff.mpr ⟨hb,hbB⟩)) _
      (mem_insert_of_mem (mem_sdiff.mpr ⟨hc,hcB⟩)) neq eq.symm
    exact (hx (z.1.symm ▸ hb)).elim
  have gi : Good.image (fun a => x-a) = missing D ∩ forward D x := by
    ext b
    constructor
    · intro hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      obtain ⟨ha,hs⟩ := mem_filter.mp ha
      exact mem_inter.mpr ⟨hs,mem_image.mpr ⟨a,ha,rfl⟩⟩
    · intro hb
      obtain ⟨bh,bf⟩ := mem_inter.mp hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp bf
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,bh⟩,rfl⟩
  have gc : (missing D ∩ forward D x).card = Good.card := by
    rw [← gi,card_image_of_injective _]
    intro a b eq
    exact sub_right_inj.mp eq
  have split : Good.card + Bad.card = D.card := card_filter_add_card_filter_not _
  have bc := card_le_card badsub
  have uv := card_union_le (B ∪ L) R
  have ul := card_union_le B L
  omega

/-- Direct finite bound on the number of points repairable with at most `d` deletions. -/
theorem finite_repair_cap {D I : Finset G} (h : DiffUnique D) (d : ℕ) (hi : I.Nonempty)
    (repair : ∀ x ∈ I, x ∉ D ∧ ∃ B ⊆ D, B.card ≤ d ∧ DiffUnique (insert x (D \ B))) :
    let l := 2*(D.card - 4*d)-2
    (I.card : ℝ) * ((l : ℝ)^2 - 6 * ((missing D).card : ℝ)) ≤
      ((missing D).card : ℝ) * ((l : ℝ)-6) := by
  apply symmetric_finite_cap h (missing_neg_closed _) _ hi
  intro x hx
  obtain ⟨hxD,B,hB,cardB,hR⟩ := repair x hx
  have cv := forward_repair_coverage h hB hxD hR
  omega

end SidonDirectedShadow

#print axioms SidonDirectedShadow.missing_neg_closed
#print axioms SidonDirectedShadow.forward_repair_coverage
#print axioms SidonDirectedShadow.finite_repair_cap

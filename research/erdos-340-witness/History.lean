import Core

set_option autoImplicit false

namespace Sidon340.History

def Reject (A : Nat → Prop) (z : Nat) : Prop :=
  ∃ a b c, Witness A z a b c

def PosDiff (A : Nat → Prop) (d : Nat) : Prop :=
  ∃ a b, A a ∧ A b ∧ a < b ∧ d + a = b

theorem reject_iff_not_admissible {A : Nat → Prop} {z : Nat}
    (hS : IsSidon A) (hz : Above A z) : Reject A z ↔ ¬ IsSidon (Insert A z) := by
  classical
  constructor
  · rintro ⟨a,b,c,hw⟩ h
    exact (insert_iff_no_witness hS hz).mp h a b c hw
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    apply (insert_iff_no_witness hS hz).mpr
    intro a b c hw
    exact hn ⟨a,b,c,hw⟩

/-- The new forbidden candidates are precisely the translate by x of
positive differences in the enlarged prefix, plus carried-over rejections.
No assumption about the distribution of the prefix is needed. -/
theorem rejection_update {A : Nat → Prop} {x y : Nat}
    (hx : Above A x) (hxy : x < y) :
    Reject (Insert A x) y ↔ Reject A y ∨ PosDiff (Insert A x) (y-x) := by
  have habove : Above (Insert A x) y := by
    intro a ha
    rcases ha with rfl | ha
    · exact hxy
    · exact Nat.lt_trans (hx a ha) hxy
  have hle : ∀ a, Insert A x a → a ≤ x := by
    intro a ha
    rcases ha with rfl | ha
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (hx a ha)
  constructor
  · rintro ⟨a,b,c,hw⟩
    have hlt := witness_lt habove hw
    have hb := hle b hw.2.1
    have hc := hle c hw.2.2.1
    by_cases hc' : c = x
    · exact Or.inr ⟨a,b,hw.1,hw.2.1,hlt.1,by have := hw.2.2.2.2; omega⟩
    · have hcA : A c := by
        rcases hw.2.2.1 with he | he
        · exact False.elim (hc' he)
        · exact he
      have hc_lt := hx c hcA
      have hbA : A b := by
        rcases hw.2.1 with he | he
        · omega
        · exact he
      have haA : A a := by
        rcases hw.1 with he | he
        · omega
        · exact he
      exact Or.inl ⟨a,b,c,haA,hbA,hcA,hw.2.2.2.1,hw.2.2.2.2⟩
  · rintro (⟨a,b,c,ha,hb,hc,hbc,he⟩ | ⟨a,b,ha,hb,hab,he⟩)
    · exact ⟨a,b,c,Or.inr ha,Or.inr hb,Or.inr hc,hbc,he⟩
    · have hbx := hle b hb
      exact ⟨a,b,x,ha,hb,Or.inl rfl,hbx,by omega⟩

/-- A newly accepted x cannot newly block a missing difference d.
All rejection at x+d must already have been present before accepting x. -/
theorem missing_difference_carryover {A : Nat → Prop} {x d : Nat}
    (hx : Above A x) (hd : 0 < d)
    (hmiss : ¬ PosDiff (Insert A x) d)
    (hr : Reject (Insert A x) (x+d)) :
    Reject A (x+d) := by
  rcases (rejection_update hx (show x < x+d by omega)).mp hr with h | h
  · exact h
  · have he : x+d-x = d := by omega
    exact False.elim (hmiss (he ▸ h))

/-- Exact mask for the next greedy acceptance; it keeps the original
prefix unchanged. -/
theorem next_admissible_iff {A : Nat → Prop} {x d : Nat}
    (hx : Above A x) (hd : 0 < d) (hS : IsSidon (Insert A x)) :
    IsSidon (Insert (Insert A x) (x+d)) ↔
      ¬ Reject A (x+d) ∧ ¬ PosDiff (Insert A x) d := by
  classical
  have hxy : x < x+d := by omega
  have habove : Above (Insert A x) (x+d) := by
    intro a ha
    rcases ha with rfl | ha
    · exact hxy
    · exact Nat.lt_trans (hx a ha) hxy
  have he : x+d-x = d := by omega
  have hupdate := rejection_update hx hxy
  rw [he] at hupdate
  have hnot := reject_iff_not_admissible hS habove
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro hr
      exact (hnot.mp (hupdate.mpr (Or.inl hr))) h
    · intro hp
      exact (hnot.mp (hupdate.mpr (Or.inr hp))) h
  · rintro ⟨hn,hp⟩
    apply Classical.byContradiction
    intro h
    rcases hupdate.mp (hnot.mpr h) with hr | hr
    · exact hn hr
    · exact hp hr

/-- If a genuine greedy gap exceeds d and d is still a missing difference,
the rejection at x+d predates x. No edited-prefix argument is used. -/
theorem greedy_shadow {A : Nat → Prop} {x d gap : Nat}
    (hx : Above A x) (hS : IsSidon (Insert A x))
    (hd : 0 < d) (hlt : d < gap)
    (hgap : ∀ t, 0 < t → t < gap → ¬ IsSidon (Insert (Insert A x) (x+t)))
    (hmiss : ¬ PosDiff (Insert A x) d) :
    Reject A (x+d) := by
  classical
  apply Classical.byContradiction
  intro hn
  exact hgap d hd hlt ((next_admissible_iff hx hd hS).mpr ⟨hn,hmiss⟩)

end Sidon340.History

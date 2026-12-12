import Core

set_option autoImplicit false

namespace Sidon340

/-- Above the old set, individual admissibility leaves exactly two further
collision types: a shared old difference and 2*x = y+a. -/
theorem insert_pair_iff {A : Nat → Prop} {x y : Nat}
    (hx : Above A x) (hxy : x < y) :
    IsSidon (Insert (Insert A x) y) ↔
      IsSidon (Insert A x) ∧ IsSidon (Insert A y) ∧
      (∀ a, A a → ∀ b, A b → x + a ≠ y + b) ∧
      (∀ a, A a → x + x ≠ y + a) := by
  constructor
  · intro hS
    have hX : IsSidon (Insert A x) :=
      isSidon_mono (fun _ h => Or.inr h) hS
    have hY : IsSidon (Insert A y) := by
      apply isSidon_mono ?_ hS
      intro a ha
      rcases ha with ha | ha
      · exact Or.inl ha
      · exact Or.inr (Or.inr ha)
    refine ⟨hX, hY, ?_, ?_⟩
    · intro a ha b hb heq
      have h := hS x (Or.inr (Or.inl rfl)) a (Or.inr (Or.inr ha))
        y (Or.inl rfl) b (Or.inr (Or.inr hb)) heq
      have hb_lt := hx b hb
      rcases h with h | h <;> omega
    · intro a ha heq
      have h := hS x (Or.inr (Or.inl rfl)) x (Or.inr (Or.inl rfl))
        y (Or.inl rfl) a (Or.inr (Or.inr ha)) heq
      have ha_lt := hx a ha
      rcases h with h | h <;> omega
  · rintro ⟨hX, hY, hCross, hDouble⟩
    have hAbove : Above (Insert A x) y := by
      intro a ha
      rcases ha with rfl | ha
      · exact hxy
      · exact Nat.lt_trans (hx a ha) hxy
    apply (insert_iff_no_witness hX hAbove).2
    intro a b c hw
    rcases hw with ⟨ha, hb, hc, _hbc, heq⟩
    have hbx : b ≤ x := by
      rcases hb with rfl | hb
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hx b hb)
    have hcx : c ≤ x := by
      rcases hc with rfl | hc
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hx c hc)
    have haA : A a := by
      rcases ha with rfl | ha
      · omega
      · exact ha
    rcases hb with rfl | hb
    · rcases hc with rfl | hc
      · exact hDouble a haA heq.symm
      · exact hCross c hc a haA heq.symm
    · rcases hc with rfl | hc
      · exact hCross b hb a haA (by omega)
      · have h := hY y (Or.inl rfl) a (Or.inr haA)
          b (Or.inr hb) c (Or.inr hc) heq
        have hb_lt := Nat.lt_trans (hx b hb) hxy
        have hc_lt := Nat.lt_trans (hx c hc) hxy
        rcases h with h | h <;> omega

/-- The additional mixed-sum obstruction for a fixed proposed pair is unique. -/
theorem cross_pair_unique {A : Nat → Prop} {x y a b c d : Nat}
    (hS : IsSidon A) (hxy : x < y)
    (ha : A a) (hb : A b) (hc : A c) (hd : A d)
    (hab : x + a = y + b) (hcd : x + c = y + d) :
    a = c ∧ b = d := by
  have heq : a + d = c + b := by omega
  rcases hS a ha d hd c hc b hb heq with h | h
  · exact ⟨h.1, h.2.symm⟩
  · omega

/-- Exact joint repair criterion in the original coordinates. -/
theorem delete_insert_pair_iff {A D : Nat → Prop} {x y : Nat}
    (hS : IsSidon A) (hx : Above A x) (hxy : x < y) :
    IsSidon (Insert (Insert (Delete A D) x) y) ↔
      (∀ a b c, Witness A x a b c → Hits D a b c) ∧
      (∀ a b c, Witness A y a b c → Hits D a b c) ∧
      (∀ a, A a → ∀ b, A b → x + a = y + b → D a ∨ D b) ∧
      (∀ a, A a → x + x = y + a → D a) := by
  classical
  have hy : Above A y := fun a ha => Nat.lt_trans (hx a ha) hxy
  constructor
  · intro h
    obtain ⟨hX, hY, hCross, hDouble⟩ :=
      (insert_pair_iff (above_delete hx) hxy).1 h
    refine ⟨(delete_insert_iff_hits hS hx).1 hX,
      (delete_insert_iff_hits hS hy).1 hY, ?_, ?_⟩
    · intro a ha b hb heq
      by_cases hda : D a
      · exact Or.inl hda
      by_cases hdb : D b
      · exact Or.inr hdb
      exact False.elim (hCross a ⟨ha, hda⟩ b ⟨hb, hdb⟩ heq)
    · intro a ha heq
      by_cases hda : D a
      · exact hda
      exact False.elim (hDouble a ⟨ha, hda⟩ heq)
  · rintro ⟨hX, hY, hCross, hDouble⟩
    apply (insert_pair_iff (above_delete hx) hxy).2
    refine ⟨(delete_insert_iff_hits hS hx).2 hX,
      (delete_insert_iff_hits hS hy).2 hY, ?_, ?_⟩
    · intro a ha b hb heq
      rcases hCross a ha.1 b hb.1 heq with hda | hdb
      · exact ha.2 hda
      · exact hb.2 hdb
    · intro a ha heq
      exact ha.2 (hDouble a ha.1 heq)

/-- Exact one-deletion / two-insertion criterion at a fixed prefix. -/
theorem one_delete_two_insert_iff {A : Nat → Prop} {x y d : Nat}
    (hS : IsSidon A) (hx : Above A x) (hxy : x < y) :
    IsSidon (Insert (Insert (Delete A (fun a => a = d)) x) y) ↔
      (∀ a b c, Witness A x a b c → a = d ∨ b = d ∨ c = d) ∧
      (∀ a b c, Witness A y a b c → a = d ∨ b = d ∨ c = d) ∧
      (∀ a, A a → ∀ b, A b → x + a = y + b → a = d ∨ b = d) ∧
      (∀ a, A a → x + x = y + a → a = d) := by
  exact delete_insert_pair_iff hS hx hxy

end Sidon340

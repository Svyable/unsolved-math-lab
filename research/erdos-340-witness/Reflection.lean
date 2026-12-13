import JointInsertion

set_option autoImplicit false

namespace Sidon340

/-- Positive deficits of old points relative to a proposed upper insertion. -/
def Reflect (A : Nat → Prop) (x : Nat) (d : Nat) : Prop :=
  ∃ a, A a ∧ d = x - a

def ShiftedSumFree (D : Nat → Prop) (δ : Nat) : Prop :=
  ∀ a, D a → ∀ b, D b → ∀ c, D c → a ≠ b + c + δ

def AvoidsGap (D : Nat → Prop) (δ : Nat) : Prop :=
  ∀ a, D a → ∀ b, D b → a ≠ b + δ

theorem reflected_positive {A : Nat → Prop} {x d : Nat}
    (hx : Above A x) (hd : Reflect A x d) : 0 < d := by
  obtain ⟨a, ha, rfl⟩ := hd
  have := hx a ha
  omega

theorem reflected_sidon {A : Nat → Prop} {x : Nat}
    (hS : IsSidon A) (hx : Above A x) : IsSidon (Reflect A x) := by
  intro u hu v hv w hw z hz heq
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  obtain ⟨c, hc, rfl⟩ := hw
  obtain ⟨d, hd, rfl⟩ := hz
  have hax := hx a ha
  have hbx := hx b hb
  have hcx := hx c hc
  have hdx := hx d hd
  have hold : a + b = c + d := by omega
  rcases hS a ha b hb c hc d hd hold with h | h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

theorem shifted_collision_reflection_iff {x δ a b c : Nat}
    (ha : a < x) (hb : b < x) (hc : c < x) :
    (x + δ) + a = b + c ↔ x - a = (x - b) + (x - c) + δ := by
  omega

theorem cross_collision_reflection_iff {x δ a b : Nat}
    (ha : a < x) (hb : b < x) :
    x + a = (x + δ) + b ↔ x - b = (x - a) + δ := by
  omega

theorem diagonal_collision_reflection_iff {x δ a : Nat}
    (ha : a < x) :
    x + x = (x + δ) + a ↔ x - a = δ := by
  omega

theorem shifted_witnesses_iff_reflected {A : Nat → Prop} {x δ : Nat}
    (hx : Above A x) :
    (∀ a b c, Witness A (x + δ) a b c → False) ↔
      ShiftedSumFree (Reflect A x) δ := by
  constructor
  · intro h u hu v hv w hw heq
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    obtain ⟨c, hc, rfl⟩ := hw
    have hold : (x + δ) + a = b + c :=
      (shifted_collision_reflection_iff (hx a ha) (hx b hb) (hx c hc)).2 heq
    rcases Nat.le_total b c with hbc | hcb
    · exact h a b c ⟨ha, hb, hc, hbc, hold⟩
    · exact h a c b ⟨ha, hc, hb, hcb, by omega⟩
  · intro h a b c hw
    exact h (x - a) ⟨a, hw.1, rfl⟩ (x - b) ⟨b, hw.2.1, rfl⟩
      (x - c) ⟨c, hw.2.2.1, rfl⟩
      ((shifted_collision_reflection_iff (hx a hw.1)
        (hx b hw.2.1) (hx c hw.2.2.1)).1 hw.2.2.2.2)

/-- At shift zero, insertion is exactly ordinary sum-freeness of the deficits. -/
theorem shifted_insert_iff_reflected {A : Nat → Prop} {x δ : Nat}
    (hS : IsSidon A) (hx : Above A x) :
    IsSidon (Insert A (x + δ)) ↔ ShiftedSumFree (Reflect A x) δ := by
  have hy : Above A (x + δ) := by
    intro a ha
    have := hx a ha
    omega
  exact (insert_iff_no_witness hS hy).trans (shifted_witnesses_iff_reflected hx)

theorem cross_iff_reflected_gap {A : Nat → Prop} {x δ : Nat}
    (hx : Above A x) :
    (∀ a, A a → ∀ b, A b → x + a ≠ (x + δ) + b) ↔
      AvoidsGap (Reflect A x) δ := by
  constructor
  · intro h u hu v hv heq
    obtain ⟨b, hb, rfl⟩ := hu
    obtain ⟨a, ha, rfl⟩ := hv
    exact h a ha b hb ((cross_collision_reflection_iff (hx a ha) (hx b hb)).2 heq)
  · intro h a ha b hb heq
    exact h (x - b) ⟨b, hb, rfl⟩ (x - a) ⟨a, ha, rfl⟩
      ((cross_collision_reflection_iff (hx a ha) (hx b hb)).1 heq)

theorem diagonal_iff_reflected_omission {A : Nat → Prop} {x δ : Nat}
    (hx : Above A x) :
    (∀ a, A a → x + x ≠ (x + δ) + a) ↔ ¬ Reflect A x δ := by
  constructor
  · intro h hd
    obtain ⟨a, ha, heq⟩ := hd
    exact h a ha ((diagonal_collision_reflection_iff (hx a ha)).2 heq.symm)
  · intro h a ha heq
    exact h ⟨a, ha, ((diagonal_collision_reflection_iff (hx a ha)).1 heq).symm⟩

/-- Exact transport to four forbidden patterns in a positive Sidon set. -/
theorem insert_pair_iff_reflected_patterns {A : Nat → Prop} {x δ : Nat}
    (hS : IsSidon A) (hx : Above A x) (hδ : 0 < δ) :
    IsSidon (Insert (Insert A x) (x + δ)) ↔
      ShiftedSumFree (Reflect A x) 0 ∧
      ShiftedSumFree (Reflect A x) δ ∧
      AvoidsGap (Reflect A x) δ ∧ ¬ Reflect A x δ := by
  have hxy : x < x + δ := by omega
  constructor
  · intro h
    obtain ⟨hX, hY, hCross, hDouble⟩ := (insert_pair_iff hx hxy).1 h
    exact ⟨(shifted_insert_iff_reflected (δ := 0) hS hx).1 hX,
      (shifted_insert_iff_reflected hS hx).1 hY,
      (cross_iff_reflected_gap hx).1 hCross,
      (diagonal_iff_reflected_omission hx).1 hDouble⟩
  · rintro ⟨hX, hY, hCross, hDouble⟩
    apply (insert_pair_iff hx hxy).2
    exact ⟨(shifted_insert_iff_reflected (δ := 0) hS hx).2 hX,
      (shifted_insert_iff_reflected hS hx).2 hY,
      (cross_iff_reflected_gap hx).2 hCross,
      (diagonal_iff_reflected_omission hx).2 hDouble⟩

end Sidon340

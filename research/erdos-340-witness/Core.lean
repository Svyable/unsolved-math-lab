import Std

set_option autoImplicit false

namespace Sidon340

/-- Sidon with repetitions allowed in each unordered pair. -/
def IsSidon (A : Nat → Prop) : Prop :=
  ∀ a, A a → ∀ b, A b → ∀ c, A c → ∀ d, A d →
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def Above (A : Nat → Prop) (x : Nat) : Prop := ∀ a, A a → a < x

def Insert (A : Nat → Prop) (x : Nat) : Nat → Prop := fun a => a = x ∨ A a

def Delete (A D : Nat → Prop) : Nat → Prop := fun a => A a ∧ ¬ D a

/-- A normalized obstruction to inserting an element above A. -/
def Witness (A : Nat → Prop) (x a b c : Nat) : Prop :=
  A a ∧ A b ∧ A c ∧ b ≤ c ∧ x + a = b + c

def Hits (D : Nat → Prop) (a b c : Nat) : Prop := D a ∨ D b ∨ D c

theorem isSidon_mono {A B : Nat → Prop}
    (h : ∀ a, B a → A a) (hS : IsSidon A) : IsSidon B := by
  intro a ha b hb c hc d hd heq
  exact hS a (h a ha) b (h b hb) c (h c hc) d (h d hd) heq

theorem above_delete {A D : Nat → Prop} {x : Nat}
    (hx : Above A x) : Above (Delete A D) x := by
  intro a ha
  exact hx a ha.1

theorem witness_lt {A : Nat → Prop} {x a b c : Nat}
    (hx : Above A x) (hw : Witness A x a b c) : a < b ∧ b ≤ c ∧ c < x := by
  obtain ⟨_, _, hc, hbc, heq⟩ := hw
  have hcx := hx c hc
  omega

/-- A normalized witness is uniquely determined by its lower endpoint. -/
theorem lower_endpoint_unique {A : Nat → Prop} {x a b c b' c' : Nat}
    (hS : IsSidon A) (hw : Witness A x a b c) (hw' : Witness A x a b' c') :
    b = b' ∧ c = c' := by
  obtain ⟨_, hb, hc, hbc, heq⟩ := hw
  obtain ⟨_, hb', hc', hbc', heq'⟩ := hw'
  have he : b + c = b' + c' := by omega
  rcases hS b hb c hc b' hb' c' hc' he with h | h
  · exact h
  · omega

/-- Upper-endpoint ownership is unique, even when an upper pair repeats. -/
theorem upper_endpoint_unique {A : Nat → Prop} {x a a' b c c' : Nat}
    (hS : IsSidon A) (hx : Above A x) (hb : A b)
    (ha : A a) (ha' : A a') (hc : A c) (hc' : A c')
    (he : x + a = b + c) (he' : x + a' = b + c') :
    a = a' ∧ c = c' := by
  have hbx := hx b hb
  have heq : c + a' = c' + a := by omega
  rcases hS c hc a' ha' c' hc' a ha heq with h | h
  · exact ⟨h.2.symm, h.1⟩
  · omega

/-- Above the old set, normalized witnesses list every new collision. -/
theorem insert_iff_no_witness {A : Nat → Prop} {x : Nat}
    (hS : IsSidon A) (hx : Above A x) :
    IsSidon (Insert A x) ↔ ∀ a b c, Witness A x a b c → False := by
  constructor
  · intro h a b c hw
    obtain ⟨ha, hb, hc, _, heq⟩ := hw
    have hbx := hx b hb
    have hcx := hx c hc
    have he := h x (Or.inl rfl) a (Or.inr ha) b (Or.inr hb) c (Or.inr hc) heq
    rcases he with he | he <;> omega
  · intro hn
    have hn' : ∀ a b c, A a → A b → A c → x + a ≠ b + c := by
      intro a b c ha hb hc he
      rcases Nat.le_total b c with h | h
      · exact hn a b c ⟨ha, hb, hc, h, he⟩
      · exact hn a c b ⟨ha, hc, hb, h, by omega⟩
    intro a ha b hb c hc d hd he
    rcases ha with rfl | ha <;> rcases hb with rfl | hb <;>
      rcases hc with rfl | hc <;> rcases hd with rfl | hd
    · exact Or.inl ⟨rfl, rfl⟩
    · have := hx d hd; omega
    · have := hx c hc; omega
    · have := hx c hc; have := hx d hd; omega
    · have := hx b hb; omega
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨rfl, by omega⟩
    · exact False.elim (hn' b c d hb hc hd he)
    · have := hx a ha; omega
    · exact Or.inr ⟨by omega, rfl⟩
    · exact Or.inl ⟨by omega, rfl⟩
    · exact False.elim (hn' a c d ha hc hd (by omega))
    · have := hx a ha; have := hx b hb; omega
    · exact False.elim (hn' d a b hd ha hb (by omega))
    · exact False.elim (hn' c a b hc ha hb (by omega))
    · exact hS a ha b hb c hc d hd he

/-- Deleting old elements admits x exactly when it hits every old witness. -/
theorem delete_insert_iff_hits {A D : Nat → Prop} {x : Nat}
    (hS : IsSidon A) (hx : Above A x) :
    IsSidon (Insert (Delete A D) x) ↔
      ∀ a b c, Witness A x a b c → Hits D a b c := by
  have hSD : IsSidon (Delete A D) := isSidon_mono (fun _ ha => ha.1) hS
  rw [insert_iff_no_witness hSD (above_delete hx)]
  constructor
  · intro h a b c hw
    apply Classical.byContradiction
    intro hn
    have hna : ¬ D a := fun hd => hn (Or.inl hd)
    have hnb : ¬ D b := fun hd => hn (Or.inr (Or.inl hd))
    have hnc : ¬ D c := fun hd => hn (Or.inr (Or.inr hd))
    exact h a b c ⟨⟨hw.1, hna⟩, ⟨hw.2.1, hnb⟩, ⟨hw.2.2.1, hnc⟩,
      hw.2.2.2.1, hw.2.2.2.2⟩
  · intro h a b c hw
    have hit := h a b c ⟨hw.1.1, hw.2.1.1, hw.2.2.1.1,
      hw.2.2.2.1, hw.2.2.2.2⟩
    rcases hit with ha | hb | hc
    · exact hw.1.2 ha
    · exact hw.2.1.2 hb
    · exact hw.2.2.1.2 hc

end Sidon340

import Lean

/-! A kernel-checkable insertion test for finite trifferent codes. -/

namespace Trifference

universe u

def Rainbow {α : Type u} (digit : α → Nat → Nat) (n : Nat) (a b c : α) : Prop :=
  ∃ i, i < n ∧ digit a i ≠ digit b i ∧ digit a i ≠ digit c i ∧ digit b i ≠ digit c i

def TrifferentOn {α : Type u} (digit : α → Nat → Nat) (n : Nat) (C : α → Prop) : Prop :=
  ∀ ⦃a b c⦄, C a → C b → C c → a ≠ b → a ≠ c → b ≠ c → Rainbow digit n a b c

theorem Rainbow.swapLeft {α : Type u} {digit : α → Nat → Nat} {n : Nat} {a b c : α}
    (h : Rainbow digit n a b c) : Rainbow digit n b a c := by
  obtain ⟨i, hi, hab, hac, hbc⟩ := h
  exact ⟨i, hi, Ne.symm hab, hbc, hac⟩

theorem Rainbow.cycle {α : Type u} {digit : α → Nat → Nat} {n : Nat} {a b c : α}
    (h : Rainbow digit n a b c) : Rainbow digit n b c a := by
  obtain ⟨i, hi, hab, hac, hbc⟩ := h
  exact ⟨i, hi, hbc, Ne.symm hab, Ne.symm hac⟩

theorem TrifferentOn.mono {α : Type u} {digit : α → Nat → Nat} {n : Nat} {A C : α → Prop}
    (h : TrifferentOn digit n C) (hsub : ∀ ⦃a⦄, A a → C a) : TrifferentOn digit n A :=
  by
    intro a b c ha hb hc hab hac hbc
    exact h (hsub ha) (hsub hb) (hsub hc) hab hac hbc

def BadPair {α : Type u} (digit : α → Nat → Nat) (n : Nat) (x a b : α) : Prop :=
  a ≠ b ∧ ¬ Rainbow digit n x a b

def CoversBadPairs {α : Type u} (digit : α → Nat → Nat) (n : Nat) (x : α)
    (C D : α → Prop) : Prop :=
  ∀ ⦃a b⦄, C a → C b → BadPair digit n x a b → D a ∨ D b

theorem insert_iff_cover {α : Type u} {digit : α → Nat → Nat} {n : Nat} {C D : α → Prop}
    {x : α} (hC : TrifferentOn digit n C) (hx : ¬ C x) :
    TrifferentOn digit n (fun a => a = x ∨ (C a ∧ ¬ D a)) ↔
      CoversBadPairs digit n x C D := by
  classical
  constructor
  · intro h a b ha hb hab
    apply Classical.byContradiction
    intro hmiss
    have hna : ¬ D a := fun hd => hmiss (Or.inl hd)
    have hnb : ¬ D b := fun hd => hmiss (Or.inr hd)
    have hxa : x ≠ a := fun e => hx (e.symm ▸ ha)
    have hxb : x ≠ b := fun e => hx (e.symm ▸ hb)
    exact hab.2 (h (Or.inl rfl) (Or.inr ⟨ha, hna⟩) (Or.inr ⟨hb, hnb⟩) hxa hxb hab.1)
  · intro h
    have paid : ∀ ⦃a b⦄, (C a ∧ ¬ D a) → (C b ∧ ¬ D b) → a ≠ b →
        Rainbow digit n x a b := by
      intro a b ha hb hab
      apply Classical.byContradiction
      intro hn
      exact (h ha.1 hb.1 ⟨hab, hn⟩).elim ha.2 hb.2
    intro a b c ha hb hc hab hac hbc
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact (hab rfl).elim
      rcases hc with rfl | hc
      · exact (hac rfl).elim
      · exact paid hb hc hbc
    · rcases hb with rfl | hb
      · rcases hc with rfl | hc
        · exact (hbc rfl).elim
        · exact (paid ha hc hac).swapLeft
      · rcases hc with rfl | hc
        · exact (paid ha hb hab).cycle
        · exact hC ha.1 hb.1 hc.1 hab hac hbc

/-- Each uncovered bad pair prevents insertion, independently of the others. -/
theorem deletion_hits_bad_pair {α : Type u} {digit : α → Nat → Nat} {n : Nat}
    {C D : α → Prop} {x a b : α} (hC : TrifferentOn digit n C) (hx : ¬ C x)
    (h : TrifferentOn digit n (fun a => a = x ∨ (C a ∧ ¬ D a))) (ha : C a)
    (hb : C b) (hab : BadPair digit n x a b) : D a ∨ D b :=
  (insert_iff_cover hC hx).mp h ha hb hab

def ternaryDigit (w i : Nat) : Nat := w / 3 ^ i % 3

def rainbowB (n a b c : Nat) : Bool :=
  (List.range n).any fun i =>
    decide (ternaryDigit a i ≠ ternaryDigit b i ∧ ternaryDigit a i ≠ ternaryDigit c i ∧
      ternaryDigit b i ≠ ternaryDigit c i)

theorem rainbowB_sound {n a b c : Nat} (h : rainbowB n a b c = true) :
    Rainbow ternaryDigit n a b c := by
  unfold rainbowB at h
  obtain ⟨i, hi, hd⟩ := List.any_eq_true.mp h
  exact ⟨i, List.mem_range.mp hi, of_decide_eq_true hd⟩

def codeCheck (n : Nat) (C : List Nat) : Bool :=
  C.all fun a => C.all fun b => C.all fun c =>
    decide (a = b ∨ a = c ∨ b = c) || rainbowB n a b c

theorem codeCheck_sound {n : Nat} {C : List Nat} (h : codeCheck n C = true) :
    TrifferentOn ternaryDigit n (· ∈ C) := by
  intro a b c ha hb hc hab hac hbc
  unfold codeCheck at h
  have h₁ := List.all_eq_true.mp h a ha
  have h₂ := List.all_eq_true.mp h₁ b hb
  have h₃ := List.all_eq_true.mp h₂ c hc
  simp [hab, hac, hbc] at h₃
  exact rainbowB_sound h₃

/-- A plateau seed, derived by a two-word swap from Mergen's public code. -/
def seed31 : List Nat :=
  [0, 2257, 4067, 4424, 5692, 7038, 10312, 12047, 13725, 17449, 18401, 21003,
    21680, 22233, 24976, 27413, 28920, 32735, 33605, 35229, 38926, 40405,
    41241, 43148, 44466, 47434, 49394, 50424, 54571, 55747, 57111]

theorem seed31_spec : seed31.length = 31 ∧ seed31.Nodup ∧
    (∀ a ∈ seed31, a < 3 ^ 10) ∧ TrifferentOn ternaryDigit 10 (· ∈ seed31) := by
  refine ⟨by decide, by decide, ?_, codeCheck_sound ?_⟩
  · intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp
      (show seed31.all (fun b => decide (b < 3 ^ 10)) = true by decide) a ha)
  · decide +kernel

/-- Replacing the first word by 1 destroys the rainbow property. -/
theorem altered_seed_rejected : codeCheck 10 (1 :: seed31.drop 1) = false := by
  decide +kernel

#print axioms altered_seed_rejected
#print axioms insert_iff_cover
#print axioms seed31_spec

end Trifference

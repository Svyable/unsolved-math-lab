import SidonMatching

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Sidon340.Boundary

def A (a : Nat) : Prop := a = 1 ∨ a = 3 ∨ a = 8 ∨ a = 17

def W : List WitnessTriple := [(1, 3, 8), (8, 1, 17)]

theorem isSidon_A : IsSidon A := by
  intro a ha b hb c hc d hd he
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl | rfl <;> omega

theorem not_above : ¬ Above A 10 := by
  intro h
  have h17 := h 17 (by unfold A; decide)
  omega

theorem witnesses_exact (a b c : Nat) :
    Witness A 10 a b c ↔
      (a = 1 ∧ b = 3 ∧ c = 8) ∨ (a = 8 ∧ b = 1 ∧ c = 17) := by
  constructor
  · intro hw
    obtain ⟨ha, hb, hc, hbc, he⟩ := hw
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;> omega
  · intro hw
    rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> unfold Witness A <;> decide

theorem witness_list_complete (w : WitnessTriple) :
    w ∈ W ↔ Witness A 10 w.1 w.2.1 w.2.2 := by
  rcases w with ⟨a, b, c⟩
  simp [W, witnesses_exact]

theorem witness_list_nodup : W.Nodup := by decide

theorem matching_one : FiniteCover.Matching (FiniteCover.Overlap witnessSupport) W 1 := by
  exact FiniteCover.Matching.pair (1, 3, 8) (8, 1, 17)
    ⟨1, by decide, by decide⟩ FiniteCover.Matching.nil

theorem matching_at_most_one (k : Nat)
    (h : FiniteCover.Matching (FiniteCover.Overlap witnessSupport) W k) : k ≤ 1 := by
  have hb := FiniteCover.matching_bound h
  have hlen : W.length = 2 := rfl
  rw [hlen] at hb
  omega

/-- No single deletion, even outside the old set, repairs insertion. -/
theorem no_single_repair (d : Nat) :
    ¬ IsSidon (Insert (Delete A (fun a => a = d)) 10) := by
  intro h
  by_cases hd3 : d = 3
  · subst d
    have he := h 10 (by unfold Insert Delete A; decide) 8 (by unfold Insert Delete A; decide)
      1 (by unfold Insert Delete A; decide) 17 (by unfold Insert Delete A; decide) (by decide)
    rcases he with he | he <;> omega
  · by_cases hd17 : d = 17
    · subst d
      have he := h 10 (by unfold Insert Delete A; decide) 1 (by unfold Insert Delete A; decide)
        3 (by unfold Insert Delete A; decide) 8 (by unfold Insert Delete A; decide) (by decide)
      rcases he with he | he <;> omega
    · have h3 : Insert (Delete A (fun a => a = d)) 10 3 :=
        Or.inr ⟨by unfold A; decide, fun he => hd3 he.symm⟩
      have h17 : Insert (Delete A (fun a => a = d)) 10 17 :=
        Or.inr ⟨by unfold A; decide, fun he => hd17 he.symm⟩
      have he := h 10 (Or.inl rfl) 10 (Or.inl rfl) 3 h3 17 h17 (by decide)
      rcases he with he | he <;> omega

private theorem repaired_isSidon : IsSidon (fun a => a = 8 ∨ a = 10 ∨ a = 17) := by
  intro a ha b hb c hc d hd he
  rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl <;> omega

theorem two_deletions_repair :
    IsSidon (Insert (Delete A (fun a => a = 1 ∨ a = 3)) 10) := by
  refine isSidon_mono ?_ repaired_isSidon
  intro a ha
  rcases ha with ha | ⟨ha, hd⟩
  · exact Or.inr (Or.inl ha)
  · rcases ha with ha | ha | ha | ha
    · exact False.elim (hd (Or.inl ha))
    · exact False.elim (hd (Or.inr ha))
    · exact Or.inl ha
    · exact Or.inr (Or.inr ha)

theorem every_repair_needs_two (D : List Nat)
    (h : IsSidon (Insert (Delete A (fun a => a ∈ D)) 10)) : 2 ≤ D.length := by
  cases D with
  | nil =>
    have he := h 10 (by unfold Insert Delete A; decide) 10 (by unfold Insert Delete A; decide)
      3 (by unfold Insert Delete A; decide) 17 (by unfold Insert Delete A; decide) (by decide)
    rcases he with he | he <;> omega
  | cons d D =>
    cases D with
    | nil =>
      have hsingle : IsSidon (Insert (Delete A (fun a => a = d)) 10) := by
        simpa using h
      exact False.elim (no_single_repair d hsingle)
    | cons e E => simp only [List.length_cons]; omega

/-- The triple-only formula predicts1; actual deletion optimum is2.
The missing collision is 10+10=3+17. -/
theorem above_hypothesis_is_essential :
    IsSidon A ∧ ¬ Above A 10 ∧
    W.length = 2 ∧
    FiniteCover.Matching (FiniteCover.Overlap witnessSupport) W 1 ∧
    (∀ k, FiniteCover.Matching (FiniteCover.Overlap witnessSupport) W k → k ≤ 1) ∧
    IsSidon (Insert (Delete A (fun a => a = 1 ∨ a = 3)) 10) ∧
    (∀ D : List Nat, IsSidon (Insert (Delete A (fun a => a ∈ D)) 10) → 2 ≤ D.length) := by
  exact ⟨isSidon_A, not_above, rfl, matching_one, matching_at_most_one,
    two_deletions_repair, every_repair_needs_two⟩

end Sidon340.Boundary

import Reflection
import SidonMatching

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Sidon340.Examples

def OfList (xs : List Nat) : Nat → Prop := fun a => a ∈ xs

theorem greedy_prefix_sidon : IsSidon (OfList [1, 2, 4, 8, 13]) := by
  unfold IsSidon OfList
  decide

theorem greedy_witnesses14 (a b c : Nat)
    (hw : Witness (OfList [1, 2, 4, 8, 13]) 14 a b c) :
    (a = 1 ∧ b = 2 ∧ c = 13) ∨ (a = 2 ∧ b = 8 ∧ c = 8) := by
  have hcheck : ∀ a ∈ ([1, 2, 4, 8, 13] : List Nat),
      ∀ b ∈ ([1, 2, 4, 8, 13] : List Nat),
      ∀ c ∈ ([1, 2, 4, 8, 13] : List Nat),
      b ≤ c → 14 + a = b + c →
      (a = 1 ∧ b = 2 ∧ c = 13) ∨ (a = 2 ∧ b = 8 ∧ c = 8) := by
    decide
  exact hcheck a hw.1 b hw.2.1 c hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2

theorem greedy_single_delete_two_witnesses :
    IsSidon (Insert (Delete (OfList [1, 2, 4, 8, 13]) (fun a => a = 2)) 14) ∧
      ¬ IsSidon (Insert (OfList [1, 2, 4, 8, 13]) 14) := by
  have hx : Above (OfList [1, 2, 4, 8, 13]) 14 := by
    unfold Above OfList
    decide
  constructor
  · apply (delete_insert_iff_hits greedy_prefix_sidon hx).2
    intro a b c hw
    rcases greedy_witnesses14 a b c hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · intro h
    have hw : Witness (OfList [1, 2, 4, 8, 13]) 14 1 2 13 := by
      unfold Witness OfList
      decide
    exact (insert_iff_no_witness greedy_prefix_sidon hx).1 h 1 2 13 hw

theorem cross_pair_needed :
    IsSidon (OfList [1, 2, 4]) ∧ IsSidon (OfList [1, 2, 5]) ∧
      (∀ a ∈ ([1, 2] : List Nat), 4 + 4 ≠ 5 + a) ∧
      ¬ IsSidon (OfList [1, 2, 4, 5]) := by
  unfold IsSidon OfList
  decide

theorem diagonal_needed :
    IsSidon (OfList [1, 2]) ∧ IsSidon (OfList [1, 3]) ∧
      (∀ a ∈ ([1] : List Nat), ∀ b ∈ ([1] : List Nat), 2 + a ≠ 3 + b) ∧
      ¬ IsSidon (OfList [1, 2, 3]) := by
  unfold IsSidon OfList
  decide

theorem joint_repair_cost_two :
    IsSidon (OfList [1, 5, 7, 8]) ∧ IsSidon (OfList [1, 8, 9, 11]) ∧
      (∀ d ∈ ([1, 5, 7, 8] : List Nat),
        ¬ IsSidon (OfList ((([1, 5, 7, 8] : List Nat).erase d) ++ [9, 11]))) := by
  unfold IsSidon OfList
  decide

theorem zero_boundary :
    IsSidon (OfList []) ∧ IsSidon (OfList [0]) ∧
      IsSidon (OfList [0, 1]) ∧ ¬ IsSidon (OfList [0, 1, 2]) := by
  unfold IsSidon OfList
  decide

theorem repeated_summands_are_essential :
    (∀ a ∈ ([1, 2, 3] : List Nat), ∀ b ∈ ([1, 2, 3] : List Nat),
      ∀ c ∈ ([1, 2, 3] : List Nat), ∀ d ∈ ([1, 2, 3] : List Nat),
      a < b → c < d → a + b = c + d → a = c ∧ b = d) ∧
      ¬ IsSidon (OfList [1, 2, 3]) ∧
      Witness (OfList [1, 2, 3]) 4 1 2 3 ∧
      Witness (OfList [1, 2, 3]) 4 2 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · unfold IsSidon OfList
    decide
  · unfold Witness OfList
    decide
  · unfold Witness OfList
    decide

/-- All normalized witnesses for candidates 9 and 11. -/
def jointWitnesses : List WitnessTriple :=
  [(1, 5, 5), (5, 7, 7), (7, 8, 8), (1, 5, 7), (5, 8, 8)]

theorem joint_witnesses_complete (a b c : Nat) :
    (Witness (OfList [1, 5, 7, 8]) 9 a b c ∨
      Witness (OfList [1, 5, 7, 8]) 11 a b c) ↔
      (a, b, c) ∈ jointWitnesses := by
  have hcheck : ∀ a ∈ ([1, 5, 7, 8] : List Nat),
      ∀ b ∈ ([1, 5, 7, 8] : List Nat),
      ∀ c ∈ ([1, 5, 7, 8] : List Nat),
      (b ≤ c ∧ (9 + a = b + c ∨ 11 + a = b + c)) ↔
      (a, b, c) ∈ jointWitnesses := by
    unfold jointWitnesses
    decide
  have hvalid : ∀ w ∈ jointWitnesses,
      Witness (OfList [1, 5, 7, 8]) 9 w.1 w.2.1 w.2.2 ∨
      Witness (OfList [1, 5, 7, 8]) 11 w.1 w.2.1 w.2.2 := by
    unfold jointWitnesses Witness OfList
    decide
  constructor
  · intro hw
    rcases hw with hw | hw
    · exact (hcheck a hw.1 b hw.2.1 c hw.2.2.1).1
        ⟨hw.2.2.2.1, Or.inl hw.2.2.2.2⟩
    · exact (hcheck a hw.1 b hw.2.1 c hw.2.2.1).1
        ⟨hw.2.2.2.1, Or.inr hw.2.2.2.2⟩
  · intro hw
    exact hvalid (a, b, c) hw

/-- Count five and maximum matching two, without the false degree-two premise. -/
theorem joint_witness_matching_two :
    jointWitnesses.Nodup ∧ jointWitnesses.length = 5 ∧
      FiniteCover.Matching (FiniteCover.Overlap witnessSupport) jointWitnesses 2 ∧
      (∀ k, FiniteCover.Matching (FiniteCover.Overlap witnessSupport)
        jointWitnesses k → k ≤ 2) := by
  refine ⟨by decide, rfl, ?_, ?_⟩
  · exact .pair (1, 5, 5) (5, 7, 7) ⟨5, by decide, by decide⟩
      (.pair (7, 8, 8) (1, 5, 7) ⟨7, by decide, by decide⟩
        (.single (5, 8, 8) .nil))
  · intro k hk
    have hb := FiniteCover.matching_bound hk
    change 2 * k ≤ 5 at hb
    omega

end Sidon340.Examples

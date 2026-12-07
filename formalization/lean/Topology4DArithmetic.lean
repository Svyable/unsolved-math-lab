import Mathlib

/-! Arithmetic and finite subgroup obligations only.
    Requires Mathlib. Not yet kernel-checked; no claim about actual manifolds.
    The allowed elements are an input from the Python model, not a Lean theorem
    about a geometric action. -/

namespace Topology4D

def allowed : Finset ℕ := {0, 15, 48, 63, 127}
def klein : Finset ℕ := {0, 15, 48, 63}

theorem forbidden_rank20 (h : 10 * (16 : ℕ) + 16 ≤ 8 * 20) : False := by
  omega

theorem geography_gap : 8 * (86 : ℕ) < 11 * 64 := by decide

theorem quotient_euler : (4 : ℕ) * 272 = 1088 := by decide

theorem quotient_betti (b2 : ℕ) (h : b2 + 2 = 272 + 2 * 5) :
    b2 = 280 := by omega

theorem quotient_canonical_square : 2 * (272 : ℕ) = 544 := by decide

theorem subgroup_bound (H : Finset ℕ) (hsub : H ⊆ allowed)
    (hclosed : ∀ a ∈ H, ∀ b ∈ H, Nat.xor a b ∈ H) :
    H.card ≤ 4 := by
  classical
  by_cases h : 127 ∈ H
  · have hsmall : H ⊆ ({0, 127} : Finset ℕ) := by
      intro a ha
      have ha' := hsub ha
      simp [allowed] at ha'
      rcases ha' with rfl | rfl | rfl | rfl | rfl
      · simp
      · exfalso
        have hx := hsub (hclosed 127 h 15 ha)
        exact (by decide : Nat.xor 127 15 ∉ allowed) hx
      · exfalso
        have hx := hsub (hclosed 127 h 48 ha)
        exact (by decide : Nat.xor 127 48 ∉ allowed) hx
      · exfalso
        have hx := hsub (hclosed 127 h 63 ha)
        exact (by decide : Nat.xor 127 63 ∉ allowed) hx
      · simp
    have hc := Finset.card_le_card hsmall
    have he : ({0, 127} : Finset ℕ).card = 2 := by decide
    omega
  · have hsmall : H ⊆ klein := by
      intro a ha
      have ha' := hsub ha
      simp [allowed] at ha'
      rcases ha' with rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · exact (h ha).elim
    have hc := Finset.card_le_card hsmall
    have he : klein.card = 4 := by decide
    omega

end Topology4D

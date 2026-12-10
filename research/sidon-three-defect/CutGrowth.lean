module
public import Lean
@[expose] public section

namespace SidonCutGrowth

/-- If the cyclic core realizes the short length in either orientation, and
the cut deletes a gap longer than that length, the short orientation survives. -/
theorem short_survives (v g d t : Nat)
    (hd : d < g) (ht : t + g ≤ v) (hor : t = d ∨ t + d = v) : t = d := by
  omega

/-- A block whose old arcs number k+1, each with length ≤ g, cannot still
have k+1 long new arcs once it also has a positive short arc. -/
theorem expanded_gap_short_count (g arcLength deleted inserted longCount shortCount shortSum : Nat)
    (hg : 0 < g)
    (hbounded : arcLength ≤ (deleted + 1) * g)
    (hcost : longCount * g + shortSum ≤ arcLength)
    (hnum : longCount + shortCount = inserted + 1)
    (hshort : shortCount = 0 ↔ shortSum = 0)
    (hexpand : deleted < inserted) :
    inserted + 1 ≤ deleted + shortCount := by
  have hlong₁ : longCount ≤ deleted + 1 := by
    by_cases h : longCount ≤ deleted + 1
    · exact h
    · have hm := Nat.mul_le_mul_right g (show deleted + 2 ≤ longCount by omega)
      have hs : (deleted + 2) * g = (deleted + 1) * g + g := by
        rw [show deleted + 2 = (deleted + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
  have hspos : shortSum ≠ 0 := fun h => by
    have hz := hshort.mpr h
    omega
  have hlong₂ : longCount ≤ deleted := by
    by_cases h : longCount ≤ deleted
    · exact h
    · have he : longCount = deleted + 1 := by omega
      rw [he] at hcost
      omega
  omega

/-- Strict length packing needs no expansion assumption. -/
theorem strictly_bounded_gap_short_count
    (g arcLength deleted inserted longCount shortCount shortSum : Nat)
    (hbounded : arcLength < (deleted + 1) * g)
    (hcost : longCount * g + shortSum ≤ arcLength)
    (hnum : longCount + shortCount = inserted + 1) :
    inserted + 1 ≤ deleted + shortCount := by
  have hl : longCount ≤ deleted := by
    by_cases h : longCount ≤ deleted
    · exact h
    · have hm := Nat.mul_le_mul_right g (show deleted + 1 ≤ longCount by omega)
      omega
  omega

end SidonCutGrowth

#print axioms SidonCutGrowth.short_survives
#print axioms SidonCutGrowth.expanded_gap_short_count
#print axioms SidonCutGrowth.strictly_bounded_gap_short_count

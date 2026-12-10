import Lean
namespace SidonMeanSpacing

/-- Starting positions of length-h integer windows containing a and b. -/
theorem commonWindowIccCard (a b h : Int) :
    max 0 (a - (b - h + 1) + 1) = max 0 (h - (b-a)) := by
  omega

/-- The grid offsets whose two points at displacement d lie in different cells. -/
theorem phaseThreshold (q d u : Nat) :
    q ≤ u + d ↔ q - d ≤ u := by
  omega

theorem phaseCount (q d : Nat) : q - (q - d) = min d q := by
  omega

/-- Exact ledger at a single positive difference: the bulk indicator is the
complement of the deleted, cross, and missing indicators. -/
theorem bulkComplement (bulk edge cross hole : Nat)
    (h : bulk + edge + cross + hole = 1) :
    bulk = 1 - (edge + cross + hole) := by
  omega

#print axioms commonWindowIccCard
#print axioms phaseThreshold
#print axioms phaseCount
#print axioms bulkComplement
end SidonMeanSpacing

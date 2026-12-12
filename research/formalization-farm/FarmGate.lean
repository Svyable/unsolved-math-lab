/-
  Formalization-farm gate logic, core-only Lean (no Mathlib).
  Mechanism credit only: these lemmas certify the bookkeeping,
  never any row's proof status. See README.md in this directory.
-/

structure Candidate where
  palomarDup : Bool
  formalProof : Bool
  researchSolved : Bool
  fcSorry : Bool
  statementPinned : Bool
  leanExit0 : Bool
  zeroSorry : Bool
  standardAxioms : Bool
  checkerControls : Bool
  ciExactHeadGreen : Bool
  packaged : Bool
  exactLabel : Bool
deriving DecidableEq

/-- Stage 1: worth a burner at all. -/
def Candidate.eligible (c : Candidate) : Bool :=
  !c.palomarDup && !c.formalProof && c.researchSolved && c.fcSorry

/-- Stages 1+5+6: every gate green at the exact head. -/
def Candidate.clickReady (c : Candidate) : Bool :=
  c.eligible && c.statementPinned && c.leanExit0 && c.zeroSorry &&
  c.standardAxioms && c.checkerControls && c.ciExactHeadGreen &&
  c.packaged && c.exactLabel

/-- A Palomar dup blocks eligibility, however green everything else is. -/
theorem dup_blocks {c : Candidate} (h : c.palomarDup = true) :
    c.eligible = false := by
  simp [Candidate.eligible, h]

/-- An existing formal_proof link blocks eligibility. -/
theorem formal_proof_blocks {c : Candidate} (h : c.formalProof = true) :
    c.eligible = false := by
  simp [Candidate.eligible, h]

/-- Click-ready implies eligible: packaging cannot resurrect a bad target. -/
theorem clickReady_eligible {c : Candidate} (h : c.clickReady = true) :
    c.eligible = true := by
  simp only [Candidate.clickReady, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1

/-- One sorry parks the row: click-ready requires zeroSorry. -/
theorem clickReady_zeroSorry {c : Candidate} (h : c.clickReady = true) :
    c.zeroSorry = true := by
  simp only [Candidate.clickReady, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

/-- Bookkeeping never inflates the count: filtering a candidate list
    by any gate yields at most as many rows as went in. -/
theorem filter_length_le (p : Candidate → Bool) (l : List Candidate) :
    (l.filter p).length ≤ l.length :=
  List.length_filter_le p l

/-- Click-ready rows are no more numerous than eligible rows:
    the farm cannot manufacture registry rows out of ineligible targets. -/
theorem clickReady_count_le_eligible (l : List Candidate) :
    (l.filter Candidate.clickReady).length ≤
      (l.filter Candidate.eligible).length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    by_cases hc : c.clickReady = true
    · have he : c.eligible = true := clickReady_eligible hc
      simp [List.filter, hc, he]; omega
    · by_cases he : c.eligible = true
      · simp [List.filter, hc, he]; omega
      · simp [List.filter, hc, he]; exact ih

-- Controls: positive / falsifier / boundary, checked by kernel decide.
def goodRow : Candidate :=
  ⟨false, false, true, true, true, true, true, true, true, true, true, true⟩

example : goodRow.clickReady = true := by decide          -- positive
example : ({ goodRow with palomarDup := true }).eligible = false := by decide
example : ({ goodRow with zeroSorry := false }).clickReady = false := by decide
example : ([] : List Candidate).filter Candidate.clickReady = [] := by decide

#print axioms dup_blocks
#print axioms clickReady_eligible
#print axioms clickReady_count_le_eligible

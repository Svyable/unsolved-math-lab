import Lean

/-!
# Finite Fang obstruction and signed defect bookkeeping

Source: README.md in this directory, commit c6939729f856fba1ab816e91ac273bbcf61938fe.
The endpoint diagnostic is deliberately the explicit weakened one, not the
unlocated full cover-zero predicate. No profile-class gap or new asymptotic
Sidon bound is claimed. Kernel verification is required before promotion.
Integer weights encode arbitrary finite rational weights by clearing a common
denominator; the scalar identity itself is algebraic.
-/
namespace FangOwnership

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def pairs (A : List Nat) : List (Nat × Nat) :=
  A.flatMap fun x => (A.filter fun y => decide (x < y)).map fun y => (x,y)

def multiplicity (A : List Nat) (d : Nat) : Nat :=
  ((pairs A).filter fun p => decide (p.2 - p.1 = d)).length

def endpoint (N H x : Nat) : Bool :=
  decide (x ≤ H ∨ N-H < x)

def owns (A : List Nat) (N H : Nat) : Bool :=
  (A.any fun x => decide (x ≤ H)) &&
  (A.any fun x => decide (N-H < x)) &&
  ((pairs A).all fun p =>
    !(endpoint N H p.1 || endpoint N H p.2) ||
      decide (multiplicity A (p.2-p.1) = 1))

def shortPerfect (A : List Nat) (H : Nat) : Bool :=
  (List.range H).all fun d => decide (multiplicity A (d+1) = 1)

def sidon (A : List Nat) : Bool :=
  (pairs A).all fun p => decide (multiplicity A (p.2-p.1) = 1)

def blockCount (A : List Nat) (L j : Nat) : Nat :=
  (A.filter fun x => decide (L*j < x ∧ x ≤ L*(j+1))).length

def witness : List Nat := [4,10,13,24,28,29,45,55,57]

theorem witness_support :
    witness.Nodup ∧ witness.length = 9 ∧
    witness.all (fun x => decide (0 < x ∧ x ≤ 57)) = true ∧
    (List.range 3).map (blockCount witness 19) = [3,3,3] := by decide

theorem witness_ownership : owns witness 57 4 = true := by decide

theorem witness_short_perfect : shortPerfect witness 4 = true := by decide

theorem witness_collision : multiplicity witness 16 = 2 := by decide

theorem witness_not_sidon : sidon witness = false := by decide

/-- Explicit refutation of the standalone weakened detector.
The distinct marks lie in [1,57], with three per block of length 19. -/
theorem local_detector_fails :
    ∃ A : List Nat, A.Nodup ∧ A.length = 9 ∧
      A.all (fun x => decide (0 < x ∧ x ≤ 57)) = true ∧
      (List.range 3).map (blockCount A 19) = [3,3,3] ∧
      owns A 57 4 = true ∧ shortPerfect A 4 = true ∧ sidon A = false := by
  exact ⟨witness, witness_support.1, witness_support.2.1,
    witness_support.2.2.1, witness_support.2.2.2,
    witness_ownership, witness_short_perfect, witness_not_sidon⟩

/-! The m=2 equal-block probability law, in units of 1/100. -/

def twoChoices (offset : Nat) : List (Nat × Nat) :=
  pairs ((List.range 5).map fun i => offset+i+1)

def draws : List (List Nat) :=
  (twoChoices 0).flatMap fun p =>
    (twoChoices 5).map fun q => [p.1,p.2,q.1,q.2]

def totals : List Nat :=
  (List.range 9).map fun d => (draws.map fun A => multiplicity A (d+1)).sum

theorem draw_count : draws.length = 100 := by decide

theorem draw_distinct : draws.Nodup := by decide

theorem draw_support :
    draws.all (fun A =>
      decide (A.length = 4) &&
      A.all (fun x => decide (0 < x ∧ x ≤ 10)) &&
      decide (blockCount A 5 0 = 2 ∧ blockCount A 5 1 = 2)) = true := by decide

theorem total_multiplicities : totals = [96,92,88,84,80,64,48,32,16] := by decide

theorem averaged_caps : totals.all (fun x => decide (x ≤ draws.length)) = true := by decide

theorem nonsidon_count : (draws.filter fun A => !(sidon A)).length = 66 := by decide

/-- The exact finite mean-cap law has non-Sidon draws, not merely a
numerical approximation to a probability distribution. -/
theorem averaged_law_not_pointwise :
    totals.all (fun x => decide (x ≤ draws.length)) = true ∧
    (draws.filter fun A => !(sidon A)).length = 66 :=
  ⟨averaged_caps, nonsidon_count⟩

/-! Missing and excess contributions on arbitrary finite multiplicity lists. -/

/-- The one-slot signed slack splits into a hole and a collision excess. -/
theorem slot_balance (r : Nat) (c : Int) :
    c * (1 - (r : Int)) =
      (if r = 0 then c else 0) - c * ((r-1 : Nat) : Int) := by
  cases r with
  | zero => simp
  | succ n =>
    have h : (1 : Int) - ((Nat.succ n : Nat) : Int) = -(n : Int) := by omega
    have hn : Nat.succ n ≠ 0 := by omega
    have hs : Nat.succ n - 1 = n := by omega
    rw [if_neg hn, hs, h, Int.mul_neg]
    omega

def signed : List (Nat × Int) → Int
  | [] => 0
  | (r,c)::xs => c*(1-(r : Int)) + signed xs

def missing : List (Nat × Int) → Int
  | [] => 0
  | (r,c)::xs => (if r = 0 then c else 0) + missing xs

def excess : List (Nat × Int) → Int
  | [] => 0
  | (r,c)::xs => c*((r-1 : Nat) : Int) + excess xs

/-- Exact finite weighted defect balance, for every multiplicity profile,
including non-Sidon profiles and arbitrary integer weights. -/
theorem weighted_balance (xs : List (Nat × Int)) :
    signed xs = missing xs - excess xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨r,c⟩
    simp only [signed, missing, excess]
    rw [slot_balance, ih]
    omega

/-- Nonnegative weights give a nonnegative excess cost. -/
theorem excess_nonnegative (xs : List (Nat × Int))
    (h : ∀ p ∈ xs, 0 ≤ p.2) : 0 ≤ excess xs := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    rcases p with ⟨r,c⟩
    have hc : 0 ≤ c := h (r,c) (by simp)
    have ht : ∀ p ∈ xs, 0 ≤ p.2 := fun p hp => h p (by simp [hp])
    have hh : 0 ≤ excess xs := ih ht
    have hm : 0 ≤ c * ((r-1 : Nat) : Int) :=
      Int.mul_nonneg hc (by omega)
    simp only [excess]
    omega

/-- With true multiplicity caps, there is no excess to conceal holes. -/
theorem excess_zero_of_caps (xs : List (Nat × Int))
    (h : ∀ p ∈ xs, p.1 ≤ 1) : excess xs = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨r,c⟩
    have hr : r ≤ 1 := h (r,c) (by simp)
    have hz : r-1 = 0 := by omega
    have ht : ∀ p ∈ xs, p.1 ≤ 1 := fun p hp => h p (by simp [hp])
    simp [excess, hz, ih ht]

theorem signed_eq_missing_of_caps (xs : List (Nat × Int))
    (h : ∀ p ∈ xs, p.1 ≤ 1) : signed xs = missing xs := by
  rw [weighted_balance, excess_zero_of_caps xs h]
  simp

end FangOwnership

#print axioms FangOwnership.witness_support
#print axioms FangOwnership.witness_ownership
#print axioms FangOwnership.witness_short_perfect
#print axioms FangOwnership.witness_collision
#print axioms FangOwnership.witness_not_sidon
#print axioms FangOwnership.local_detector_fails
#print axioms FangOwnership.draw_count
#print axioms FangOwnership.draw_distinct
#print axioms FangOwnership.draw_support
#print axioms FangOwnership.total_multiplicities
#print axioms FangOwnership.averaged_caps
#print axioms FangOwnership.nonsidon_count
#print axioms FangOwnership.averaged_law_not_pointwise
#print axioms FangOwnership.slot_balance
#print axioms FangOwnership.weighted_balance
#print axioms FangOwnership.excess_nonnegative
#print axioms FangOwnership.excess_zero_of_caps
#print axioms FangOwnership.signed_eq_missing_of_caps

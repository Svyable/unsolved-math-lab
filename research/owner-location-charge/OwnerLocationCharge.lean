/-
One definition to solve them all (sorta) — owner-location charge.
Sven, 2026-12-11 22:28 CST. Core-only Lean, no Mathlib.
Masses are Nat-scaled (common denominator cleared); the analytic
content of each front lives in named hypotheses, never in this file.

THE DEFINITION. A charge system is a finite list of sites. Each site
has a LOCATION (where the owner sits: offset a in #460, anchor s in
Sidon, parent rank R in Collatz, window in #153), a BUDGET priced by
that location, and a CHARGE actually carried there. The excess at
price T is sum over sites of (charge - T * budget)+, truncated
pointwise. Location enters only through the pairing of charge to
budget: the same charge multiset and budget multiset can have
different excess (proved below). That pairing sensitivity is exactly
what translation-invariant tests cannot see (Sidon homometric kill),
what constant-1 transfer assumed away (#460 Y=37 kill), and what a
rank-paid edge must respect strictly (Collatz).

Clone inherits the plan, never the status: instantiating this
definition on a front proves nothing about that front. Each front
earns status only by passing its promotion test (README).
-/

namespace OwnerLocation

/-- One site: an owner at a location, with location-priced budget
and charge actually carried. -/
structure Site where
  loc : Nat
  budget : Nat
  charge : Nat
deriving DecidableEq, Repr

/-- A charge system: finitely many sites. -/
abbrev System := List Site

def totalCharge : System → Nat
  | [] => 0
  | s :: ss => s.charge + totalCharge ss

def totalBudget : System → Nat
  | [] => 0
  | s :: ss => s.budget + totalBudget ss

/-- Excess at price T: pointwise truncated overage. This is the one
quantity every front must bound, construct, or certify. -/
def excess (T : Nat) : System → Nat
  | [] => 0
  | s :: ss => (s.charge - T * s.budget) + excess T ss

/-- THE SPINE: total charge ≤ T * total budget + excess.
Every flip lemma is a bound on one RHS term, or a construction
making excess large cheaply. -/
theorem spine (T : Nat) : ∀ sys : System,
    totalCharge sys ≤ T * totalBudget sys + excess T sys
  | [] => by simp [totalCharge, totalBudget, excess]
  | s :: ss => by
      have ih := spine T ss
      simp only [totalCharge, totalBudget, excess]
      have hmul : T * (s.budget + totalBudget ss)
          = T * s.budget + T * totalBudget ss := Nat.mul_add _ _ _
      omega

/-- Transfer (460 shape): large charge + small excess forces large
budget. With charge ≍ log Y, T = sqrt(log Y), excess = o(log Y),
this is M(Y) >> sqrt(log Y), modulo scaling. -/
theorem budget_forced {T L E : Nat} {sys : System}
    (hcharge : L ≤ totalCharge sys) (hexcess : excess T sys ≤ E) :
    L ≤ T * totalBudget sys + E := by
  have h := spine T sys
  omega

/-- Dichotomy (no third hiding place): small budget + large charge
forces large excess somewhere — many primes per owner, delayed
acquisition, clustered anchors, or an unpaid edge. -/
theorem excess_forced {T L E : Nat} {sys : System}
    (hcharge : L ≤ totalCharge sys)
    (hsmall : T * totalBudget sys + E < L) :
    E < excess T sys := by
  have h := spine T sys
  omega

/-- Zero excess iff every site is within budget (pointwise).
Collatz strictness is T = 1, budget = R - 1: charge = R is excess 1,
unpaid. Equality never pays. -/
theorem excess_eq_zero_iff (T : Nat) : ∀ sys : System,
    excess T sys = 0 ↔ ∀ s ∈ sys, s.charge ≤ T * s.budget
  | [] => by simp [excess]
  | s :: ss => by
      have ih := excess_eq_zero_iff T ss
      simp only [excess, List.mem_cons]
      constructor
      · intro h x hx
        have h1 : s.charge - T * s.budget = 0 := by omega
        have h2 : excess T ss = 0 := by omega
        rcases hx with rfl | hx
        · omega
        · exact ih.mp h2 x hx
      · intro h
        have h1 := h s (Or.inl rfl)
        have h2 : excess T ss = 0 :=
          ih.mpr (fun x hx => h x (Or.inr hx))
        omega

/-- LOCATION SENSITIVITY (the definition's teeth): same locations,
same charge multiset, same budget multiset, different pairing of
charge to location-priced budget — excess 9 versus 0. Any test
seeing only multisets (translation-invariant / lag-count tests)
cannot distinguish these systems. Sidon homometric witness
{0,1,4,10,12,17} vs {0,1,8,11,13,17}, anchored counts 3 ≠ 2,
is this phenomenon in the wild. -/
theorem location_matters :
    let sysA : System := [⟨0, 1, 10⟩, ⟨1, 10, 1⟩]
    let sysB : System := [⟨0, 1, 1⟩, ⟨1, 10, 10⟩]
    totalCharge sysA = totalCharge sysB
      ∧ totalBudget sysA = totalBudget sysB
      ∧ excess 1 sysA = 9 ∧ excess 1 sysB = 0 := by
  decide

/-- Relocation lemma: moving charge onto a larger-budget owner never
increases excess. Optimal assignment pairs largest charges with
largest budgets; a front where location forbids that pairing pays
the difference as excess. This is the finite shadow of anchored
vs translation-invariant, and of owner multiplicity in #460. -/
theorem relocation_not_worse {T b1 b2 h1 h2 : Nat} (hb : b1 ≤ b2)
    (hh : h1 ≤ h2) :
    (h2 - T * b2) + (h1 - T * b1) ≤ (h2 - T * b1) + (h1 - T * b2) := by
  have hT : T * b1 ≤ T * b2 := Nat.mul_le_mul_left T hb
  omega

/-- Certificate interface (153 shape): statistic = constant +
nonnegative certificate mass implies statistic ≥ constant. Here
excess plays the certificate role (Q ≥ 0 in Bendkule's split
f = c + Q); the mathematics is producing the split with
location-sensitive (window) data, not in this inequality. -/
theorem lower_bound_of_certificate {f c q : Nat} (h : f = c + q) :
    c ≤ f := by omega

/-- Strict paid edge (Collatz shape): a path whose every edge charge
is < R has zero excess at budget R - 1; one edge at exactly R
creates excess. Crossing at parent rank is unpaid, in the
definition, not by convention. -/
theorem strict_paid {R : Nat} (hR : 0 < R) {sys : System}
    (hbudget : ∀ s ∈ sys, s.budget = R - 1)
    (hcharge : ∀ s ∈ sys, s.charge < R) :
    excess 1 sys = 0 := by
  rw [excess_eq_zero_iff]
  intro s hs
  rw [hbudget s hs]
  simp only [Nat.one_mul]
  have := hcharge s hs
  omega

theorem equal_rank_unpaid {R loc : Nat} (hR : 0 < R) :
    excess 1 [⟨loc, R - 1, R⟩] = 1 := by
  simp [excess]
  omega

/-- Controls: positive / falsifier / boundary, by decide.
Positive: within-budget system, excess 0.
Falsifier: constant-1 transfer shape — charge exceeds budget,
excess positive (the Y=37 mechanism in miniature).
Boundary: empty system; zero budget with positive charge. -/
theorem controls :
    excess 1 [⟨0, 5, 5⟩, ⟨1, 3, 2⟩] = 0
      ∧ excess 1 [⟨29, 1, 2⟩] = 1
      ∧ excess 7 ([] : System) = 0
      ∧ excess 100 [⟨0, 0, 4⟩] = 4
      ∧ totalCharge [⟨0, 5, 5⟩, ⟨1, 3, 2⟩] = 7 := by
  decide

#print axioms spine
#print axioms budget_forced
#print axioms excess_forced
#print axioms excess_eq_zero_iff
#print axioms location_matters
#print axioms relocation_not_worse
#print axioms lower_bound_of_certificate
#print axioms strict_paid
#print axioms equal_rank_unpaid
#print axioms controls

end OwnerLocation

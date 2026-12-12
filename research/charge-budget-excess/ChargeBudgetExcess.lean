/-
Charge / budget / excess bridge — the Svyable mechanism, formalized fully.
Sven, 2026-12-12. Unifies PR #93 (one definition: owner-location charge,
merged) and PR #94 (bridge everything, open) into one exact spine with
instance interfaces for Erdős #460, Sidon #30 Joint 2, Collatz, Erdős #153.

Core-only Lean 4.36.0, no Mathlib. Masses are Nat-scaled (common
denominator cleared); every analytic input of a front lives in a named
hypothesis of its instance interface, never in this file. Clone inherits
the plan, never the status: instantiating the spine on a front proves
nothing about that front. Each front earns status only by discharging
its owed hypotheses in its own closure (hypothesis ledger in README.md).

THE DEFINITION. A charge system is a finite list of sites. Each site has
a LOCATION (owner offset a in #460, anchor s in Sidon, parent in Collatz,
window in #153), a BUDGET priced by that location, and a CHARGE carried
there. At price T:
  excess_T = sum_sites (charge - T * budget)_+   (pointwise truncated)
  slack_T  = sum_sites (T * budget - charge)_+
Location enters only through the pairing of charge to budget.
-/

namespace ChargeBudgetExcess

/-- One site: an owner at a location, location-priced budget, charge. -/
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

/-- Excess at price T: pointwise truncated overage. The one quantity
every front must bound, construct, or certify. -/
def excess (T : Nat) : System → Nat
  | [] => 0
  | s :: ss => (s.charge - T * s.budget) + excess T ss

/-- Slack at price T: pointwise truncated headroom. -/
def slack (T : Nat) : System → Nat
  | [] => 0
  | s :: ss => (T * s.budget - s.charge) + slack T ss

/-- Capped charge: charge truncated at the priced budget, pointwise. -/
def capped (T : Nat) : System → Nat
  | [] => 0
  | s :: ss => Nat.min s.charge (T * s.budget) + capped T ss

/-! ## The exact spine: identity first, inequality as corollary -/

/-- THE IDENTITY (lossless ledger): charge + slack = T·budget + excess.
Nothing hides: every unit of charge is either inside priced budget or
counted in excess, and unused budget is counted in slack. -/
theorem identity (T : Nat) : ∀ sys : System,
    totalCharge sys + slack T sys
      = T * totalBudget sys + excess T sys
  | [] => by simp [totalCharge, totalBudget, excess, slack]
  | s :: ss => by
      have ih := identity T ss
      simp only [totalCharge, totalBudget, excess, slack]
      have hmul : T * (s.budget + totalBudget ss)
          = T * s.budget + T * totalBudget ss := Nat.mul_add _ _ _
      omega

/-- THE SPINE: total charge ≤ T · total budget + excess. -/
theorem spine (T : Nat) (sys : System) :
    totalCharge sys ≤ T * totalBudget sys + excess T sys := by
  have h := identity T sys
  omega

/-- Charge splits exactly into capped part plus excess. -/
theorem charge_eq_capped_add_excess (T : Nat) : ∀ sys : System,
    totalCharge sys = capped T sys + excess T sys
  | [] => by simp [totalCharge, capped, excess]
  | s :: ss => by
      have ih := charge_eq_capped_add_excess T ss
      simp only [totalCharge, capped, excess]
      rcases Nat.le_total s.charge (T * s.budget) with hle | hle
      · have hmin : Nat.min s.charge (T * s.budget) = s.charge := Nat.min_eq_left hle
        omega
      · have hmin : Nat.min s.charge (T * s.budget) = T * s.budget := Nat.min_eq_right hle
        omega

/-- The capped part never exceeds the priced budget. -/
theorem capped_le (T : Nat) : ∀ sys : System,
    capped T sys ≤ T * totalBudget sys
  | [] => by simp [capped, totalBudget]
  | s :: ss => by
      have ih := capped_le T ss
      simp only [capped, totalBudget]
      have hmul : T * (s.budget + totalBudget ss)
          = T * s.budget + T * totalBudget ss := Nat.mul_add _ _ _
      have hmin : Nat.min s.charge (T * s.budget) ≤ T * s.budget :=
        Nat.min_le_right _ _
      omega

/-- Transfer: large charge + small excess forces large budget.
(#460 shape: charge ≍ log Y, T = √(log Y), excess = o(log Y)
forces budget mass M(Y) >> √(log Y), modulo scaling.) -/
theorem budget_forced {T L E : Nat} {sys : System}
    (hcharge : L ≤ totalCharge sys) (hexcess : excess T sys ≤ E) :
    L ≤ T * totalBudget sys + E := by
  have h := spine T sys
  omega

/-- Dichotomy (no third hiding place): small budget + large charge
forces large excess somewhere. -/
theorem excess_forced {T L E : Nat} {sys : System}
    (hcharge : L ≤ totalCharge sys)
    (hsmall : T * totalBudget sys + E < L) :
    E < excess T sys := by
  have h := spine T sys
  omega

/-- Promotion template: charge lower bound + excess bound + budget
upper bound compose into one bound. Every instance interface below is
this template with front-specific names for the three hypotheses;
the mathematics is discharging them, not composing them. -/
theorem promotion {T L E B : Nat} {sys : System}
    (hcharge : L ≤ totalCharge sys) (hexcess : excess T sys ≤ E)
    (hbudget : totalBudget sys ≤ B) :
    L ≤ T * B + E := by
  have h := budget_forced hcharge hexcess
  have hmul : T * totalBudget sys ≤ T * B :=
    Nat.mul_le_mul_left T hbudget
  omega

/-! ## Pointwise characterizations -/

/-- Zero excess iff every site is within priced budget (pointwise).
Aggregate smallness is not a substitute: see `pointwise_of_excess_le`
for exactly what an aggregate bound does buy. -/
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

/-- Zero slack iff every site saturates its priced budget. -/
theorem slack_eq_zero_iff (T : Nat) : ∀ sys : System,
    slack T sys = 0 ↔ ∀ s ∈ sys, T * s.budget ≤ s.charge
  | [] => by simp [slack]
  | s :: ss => by
      have ih := slack_eq_zero_iff T ss
      simp only [slack, List.mem_cons]
      constructor
      · intro h x hx
        have h1 : T * s.budget - s.charge = 0 := by omega
        have h2 : slack T ss = 0 := by omega
        rcases hx with rfl | hx
        · omega
        · exact ih.mp h2 x hx
      · intro h
        have h1 := h s (Or.inl rfl)
        have h2 : slack T ss = 0 :=
          ih.mpr (fun x hx => h x (Or.inr hx))
        omega

/-- An aggregate excess bound buys a pointwise bound with the same
constant: every site's charge ≤ priced budget + E. -/
theorem pointwise_of_excess_le {T E : Nat} :
    ∀ {sys : System}, excess T sys ≤ E →
      ∀ s ∈ sys, s.charge ≤ T * s.budget + E
  | [], _, s, hs => by simp at hs
  | x :: xs, h, s, hs => by
      simp only [excess] at h
      rcases List.mem_cons.mp hs with rfl | hs
      · omega
      · have ih := pointwise_of_excess_le (T := T) (E := E) (sys := xs) (by omega) s hs
        omega

/-- Excess has an address: if total excess exceeds k per site on
average, some single site carries excess > k. (PR #94's
`exists_owner_excess_gt`, in system form.) -/
theorem exists_address {T k : Nat} :
    ∀ {sys : System}, k * sys.length < excess T sys →
      ∃ s ∈ sys, k < s.charge - T * s.budget
  | [], h => by simp [excess] at h
  | x :: xs, h => by
      simp only [excess, List.length_cons] at h
      by_cases hx : k < x.charge - T * x.budget
      · exact ⟨x, List.mem_cons_self, hx⟩
      · have hmul : k * (xs.length + 1) = k * xs.length + k := by
          rw [Nat.mul_add, Nat.mul_one]
        have htail : k * xs.length < excess T xs := by omega
        obtain ⟨s, hs, hks⟩ := exists_address htail
        exact ⟨s, List.mem_cons_of_mem x hs, hks⟩

/-- Pointwise overage bound gives aggregate bound, linear in sites. -/
theorem excess_le_of_pointwise {T E : Nat} :
    ∀ {sys : System}, (∀ s ∈ sys, s.charge ≤ T * s.budget + E) →
      excess T sys ≤ sys.length * E
  | [], _ => by simp [excess]
  | x :: xs, h => by
      have hx := h x (List.mem_cons_self)
      have ih := excess_le_of_pointwise
        (fun s hs => h s (List.mem_cons_of_mem x hs))
      simp only [excess, List.length_cons]
      have hmul : (xs.length + 1) * E = xs.length * E + E := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-! ## Monotonicity, splitting, scaling -/

/-- Excess is antitone in price: raising T never creates excess. -/
theorem excess_antitone {T T' : Nat} (hT : T ≤ T') :
    ∀ sys : System, excess T' sys ≤ excess T sys
  | [] => by simp [excess]
  | s :: ss => by
      have ih := excess_antitone hT ss
      simp only [excess]
      have hmul : T * s.budget ≤ T' * s.budget :=
        Nat.mul_le_mul_right s.budget hT
      omega

/-- Slack is monotone in price (dual of `excess_antitone`). -/
theorem slack_monotone {T T' : Nat} (hT : T ≤ T') :
    ∀ sys : System, slack T sys ≤ slack T' sys
  | [] => by simp [slack]
  | s :: ss => by
      have ih := slack_monotone hT ss
      simp only [slack]
      have hmul : T * s.budget ≤ T' * s.budget :=
        Nat.mul_le_mul_right s.budget hT
      omega

/-- Splitting a system splits every ledger exactly. -/
theorem excess_append (T : Nat) : ∀ a b : System,
    excess T (a ++ b) = excess T a + excess T b
  | [], b => by simp [excess]
  | s :: ss, b => by
      have ih := excess_append T ss b
      simp only [List.cons_append, excess]
      omega

theorem totalCharge_append : ∀ a b : System,
    totalCharge (a ++ b) = totalCharge a + totalCharge b
  | [], b => by simp [totalCharge]
  | s :: ss, b => by
      have ih := totalCharge_append ss b
      simp only [List.cons_append, totalCharge]
      omega

theorem totalBudget_append : ∀ a b : System,
    totalBudget (a ++ b) = totalBudget a + totalBudget b
  | [], b => by simp [totalBudget]
  | s :: ss, b => by
      have ih := totalBudget_append ss b
      simp only [List.cons_append, totalBudget]
      omega

/-- Excess never exceeds total charge; at price 0 it equals it. -/
theorem excess_le_charge (T : Nat) : ∀ sys : System,
    excess T sys ≤ totalCharge sys
  | [] => by simp [excess, totalCharge]
  | s :: ss => by
      have ih := excess_le_charge T ss
      simp only [excess, totalCharge]
      omega

theorem excess_zero_price : ∀ sys : System,
    excess 0 sys = totalCharge sys
  | [] => by simp [excess, totalCharge]
  | s :: ss => by
      have ih := excess_zero_price ss
      simp only [excess, totalCharge, Nat.zero_mul, Nat.sub_zero]
      omega

/-- Uniform budget: if every site's budget is W, total budget is
`length * W`. (Sidon naive budget |S|·W is this lemma.) -/
theorem totalBudget_uniform {W : Nat} :
    ∀ {sys : System}, (∀ s ∈ sys, s.budget = W) →
      totalBudget sys = sys.length * W
  | [], _ => by simp [totalBudget]
  | x :: xs, h => by
      have hx := h x (List.mem_cons_self)
      have ih := totalBudget_uniform
        (fun s hs => h s (List.mem_cons_of_mem x hs))
      simp only [totalBudget, List.length_cons]
      rw [hx, ih, Nat.add_mul, Nat.one_mul]; omega

/-! ## Aggregation hides excess; location pairing creates it -/

/-- Merging two sites into one (budgets and charges added) never
increases excess: coarsening can only hide overage inside pooled
budget. This is why aggregate / translation-invariant tests are
blind: they evaluate the merged system. -/
theorem merge_not_worse (T : Nat) (s₁ s₂ : Site) :
    excess T [⟨s₁.loc, s₁.budget + s₂.budget, s₁.charge + s₂.charge⟩]
      ≤ excess T [s₁, s₂] := by
  simp only [excess]
  have hmul : T * (s₁.budget + s₂.budget)
      = T * s₁.budget + T * s₂.budget := Nat.mul_add _ _ _
  omega

/-- Full aggregation: the single merged site carrying total budget and
total charge has excess ≤ the system's excess. Any test seeing only
totals therefore lower-bounds excess and can miss all of it
(`location_matters`: totals equal, excess 9 vs 0). -/
theorem aggregate_not_worse (T : Nat) : ∀ sys : System,
    (totalCharge sys - T * totalBudget sys) ≤ excess T sys
  | [] => by simp [totalCharge, totalBudget, excess]
  | s :: ss => by
      have ih := aggregate_not_worse T ss
      simp only [totalCharge, totalBudget, excess]
      have hmul : T * (s.budget + totalBudget ss)
          = T * s.budget + T * totalBudget ss := Nat.mul_add _ _ _
      omega

/-- LOCATION SENSITIVITY (the definition's teeth): same locations,
same charge multiset, same budget multiset, different pairing of
charge to location-priced budget — excess 9 versus 0. Multiset-only
tests cannot distinguish these systems. Sidon homometric witness
(anchored counts 3 ≠ 2) is this phenomenon in the wild. -/
theorem location_matters :
    let sysA : System := [⟨0, 1, 10⟩, ⟨1, 10, 1⟩]
    let sysB : System := [⟨0, 1, 1⟩, ⟨1, 10, 10⟩]
    totalCharge sysA = totalCharge sysB
      ∧ totalBudget sysA = totalBudget sysB
      ∧ excess 1 sysA = 9 ∧ excess 1 sysB = 0 := by
  decide

/-- Relocation: pairing the larger charge with the larger budget never
increases excess (pairwise rearrangement). A front where location
forbids that pairing pays the difference as excess. -/
theorem relocation_not_worse {T b₁ b₂ h₁ h₂ : Nat} (hb : b₁ ≤ b₂)
    (hh : h₁ ≤ h₂) :
    (h₂ - T * b₂) + (h₁ - T * b₁) ≤ (h₂ - T * b₁) + (h₁ - T * b₂) := by
  have hT : T * b₁ ≤ T * b₂ := Nat.mul_le_mul_left T hb
  omega

/-- Permuting sites (relabeling locations together with their budget
and charge) changes nothing: only the pairing matters, not order. -/
theorem excess_perm {T : Nat} {a b : System} (h : List.Perm a b) :
    excess T a = excess T b := by
  induction h with
  | nil => rfl
  | cons s _ ih => simp only [excess]; omega
  | swap s₁ s₂ _ => simp only [excess]; omega
  | trans _ _ ih₁ ih₂ => omega

theorem totalCharge_perm {a b : System} (h : List.Perm a b) :
    totalCharge a = totalCharge b := by
  induction h with
  | nil => rfl
  | cons s _ ih => simp only [totalCharge]; omega
  | swap s₁ s₂ _ => simp only [totalCharge]; omega
  | trans _ _ ih₁ ih₂ => omega

theorem totalBudget_perm {a b : System} (h : List.Perm a b) :
    totalBudget a = totalBudget b := by
  induction h with
  | nil => rfl
  | cons s _ ih => simp only [totalBudget]; omega
  | swap s₁ s₂ _ => simp only [totalBudget]; omega
  | trans _ _ ih₁ ih₂ => omega

/-! ## Strictness and quantifier guards -/

/-- Strict paid edge (Collatz shape): every edge charge < R gives zero
excess at budget R − 1. Equality never pays, in the definition. -/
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

/-- One edge at exactly parent rank R creates excess exactly 1. -/
theorem equal_rank_unpaid {R loc : Nat} (hR : 0 < R) :
    excess 1 [⟨loc, R - 1, R⟩] = 1 := by
  simp only [excess, Nat.one_mul]
  omega

/-- Certificate interface (#153 shape): statistic = constant +
nonnegative certificate mass implies statistic ≥ constant. The
mathematics is producing the split with location-sensitive data. -/
theorem lower_bound_of_certificate {f c q : Nat} (h : f = c + q) :
    c ≤ f := by omega

/-- Quantifier guard (#1201 lesson, #517 liminf face): pair-average
exactly 1 at every scale is compatible with zeros infinitely often.
Averaged/density input never closes a pointwise target. -/
def altSeq (n : Nat) : Nat := 2 * (n % 2)

theorem altSeq_pair (k : Nat) :
    altSeq (2 * k) + altSeq (2 * k + 1) = 2 ∧ altSeq (2 * k) = 0 := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  simp [altSeq, h1, Nat.mul_mod_right]

/-! ## Instance interfaces — conditional, hypothesis ledgers in README

Each theorem below is PURE as a conditional: its hypotheses are the
front's owed inputs, named exactly. Discharging them is the front's
work; nothing here transfers status. -/

/-- #460 interface. Sites = owner offsets a, budget = scaled 1/a,
charge = scaled H_a, T = scaled √(log Y), totalBudget = scaled M(Y)
identification is itself an owed hypothesis (README ledger).
Transfer direction: charge large + excess small ⟹ budget forced. -/
theorem inst460_transfer {T L E : Nat} {owners : System}
    (hcharge : L ≤ totalCharge owners)
    (hexcess : excess T owners ≤ E) :
    L ≤ T * totalBudget owners + E :=
  budget_forced hcharge hexcess

/-- #460 dichotomy: budget small + charge large ⟹ excess has an
address: some owner carries per-site excess > k. Bounded middle
therefore forces many primes per owner or delayed acquisition,
at a named owner — no third hiding place. -/
theorem inst460_dichotomy_address {T L E k : Nat} {owners : System}
    (hcharge : L ≤ totalCharge owners)
    (hsmall : T * totalBudget owners + E < L)
    (hk : k * owners.length ≤ E) :
    ∃ s ∈ owners, k < s.charge - T * s.budget := by
  have h := excess_forced hcharge hsmall
  exact exists_address (by omega)

/-- Sidon #30 Joint 2 interface. Sites = anchors s ∈ S, budget = naive
per-anchor W, charge = anchored demand J_s, T = 1 (scaled).
Demand D ≤ total charge and excess ≤ E force D ≤ |S|·W + E;
a uniform-δ promotion is the owed statement that profile demand
violates this with E replaced by the Joint-1 allowance. -/
theorem instSidon_demand {D E W : Nat} {anchors : System}
    (hbudget : ∀ s ∈ anchors, s.budget = W)
    (hdemand : D ≤ totalCharge anchors)
    (hexcess : excess 1 anchors ≤ E) :
    D ≤ anchors.length * W + E := by
  have h := budget_forced hdemand hexcess
  rw [totalBudget_uniform hbudget] at h
  simpa using h

/-- Collatz interface. Sites = path edges, budget = R − 1 (parent rank
R, strict), charge = edge cost. Zero excess iff every edge is paid
strictly below parent rank. One crossing is added reach, not cover:
the owed hypothesis is a uniform rule producing such paths for every
survivor (README ledger). -/
theorem instCollatz_paid_iff {R : Nat} (hR : 0 < R) {path : System}
    (hbudget : ∀ s ∈ path, s.budget = R - 1) :
    excess 1 path = 0 ↔ ∀ s ∈ path, s.charge < R := by
  rw [excess_eq_zero_iff]
  constructor
  · intro h s hs
    have hs' := h s hs
    rw [hbudget s hs] at hs'
    simp only [Nat.one_mul] at hs'
    omega
  · intro h s hs
    rw [hbudget s hs]
    simp only [Nat.one_mul]
    have := h s hs
    omega

/-- #153 interface. Windows carry statistic f; if every window splits
as constant c plus certificate mass, every window is ≥ c. Owed:
producing the split (degree-120 certificate data, reflected checker,
window-stability reduction) — README ledger. -/
theorem inst153_certificate {c : Nat} {windows : List Nat}
    (hsplit : ∀ f ∈ windows, ∃ q : Nat, f = c + q) :
    ∀ f ∈ windows, c ≤ f := by
  intro f hf
  obtain ⟨q, hq⟩ := hsplit f hf
  exact lower_bound_of_certificate hq

/-! ## Controls: positive / falsifier / boundary, by decide -/

theorem controls :
    -- positive: within budget, excess 0, identity tight
    excess 1 [⟨0, 5, 5⟩, ⟨1, 3, 2⟩] = 0
      -- falsifier: constant-1 transfer shape, excess positive
      ∧ excess 1 [⟨29, 1, 2⟩] = 1
      ∧ ¬ (totalCharge [⟨0, 3, 10⟩] ≤ 1 * totalBudget [⟨0, 3, 10⟩])
      -- boundary: empty system, zero budget, zero price, zero charge
      ∧ excess 7 ([] : System) = 0
      ∧ excess 100 [⟨0, 0, 4⟩] = 4
      ∧ excess 0 [⟨0, 9, 4⟩] = 4
      ∧ excess 3 [⟨0, 9, 0⟩] = 0
      -- aggregation hides: merged excess 0, split excess 9
      ∧ excess 1 [⟨0, 11, 11⟩] = 0
      ∧ totalCharge [⟨0, 5, 5⟩, ⟨1, 3, 2⟩] = 7 := by
  decide

#print axioms identity
#print axioms spine
#print axioms charge_eq_capped_add_excess
#print axioms capped_le
#print axioms budget_forced
#print axioms excess_forced
#print axioms promotion
#print axioms excess_eq_zero_iff
#print axioms slack_eq_zero_iff
#print axioms pointwise_of_excess_le
#print axioms exists_address
#print axioms excess_le_of_pointwise
#print axioms excess_antitone
#print axioms slack_monotone
#print axioms excess_append
#print axioms totalCharge_append
#print axioms totalBudget_append
#print axioms excess_le_charge
#print axioms excess_zero_price
#print axioms totalBudget_uniform
#print axioms merge_not_worse
#print axioms aggregate_not_worse
#print axioms location_matters
#print axioms relocation_not_worse
#print axioms excess_perm
#print axioms totalCharge_perm
#print axioms totalBudget_perm
#print axioms strict_paid
#print axioms equal_rank_unpaid
#print axioms lower_bound_of_certificate
#print axioms altSeq_pair
#print axioms inst460_transfer
#print axioms inst460_dichotomy_address
#print axioms instSidon_demand
#print axioms instCollatz_paid_iff
#print axioms inst153_certificate
#print axioms controls

end ChargeBudgetExcess

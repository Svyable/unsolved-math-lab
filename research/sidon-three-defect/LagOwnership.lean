import Lean

namespace SidonLagOwnership

/-- A distance contributes its length only when selected by the rank cutoff. -/
def selected (p : Int → Bool) (d : Int) : Int :=
  if p d then d else 0

def thresholdCharge (T : Int) (p : Int → Bool) (d : Int) : Int :=
  if p d then T else 0

def prefixWeight (T d : Int) : Int := max 0 (T - d)

/-- Transport cost across the ideal threshold: selected lengths above it
and unselected lengths below it. -/
def transport (T : Int) (p : Int → Bool) (d : Int) : Int :=
  if p d then max 0 (d - T) else max 0 (T - d)

theorem pointwise_ledger (T d : Int) (p : Int → Bool) :
    selected p d + prefixWeight T d =
      thresholdCharge T p d + transport T p d := by
  cases h : p d <;> simp [selected, prefixWeight, thresholdCharge, transport, h] <;> omega

/-- Exact finite weighted inventory identity; no limiting or geometric
assumptions are used. Distinctness of the list is needed only when applying
it to a Sidon distance inventory rather than a multiset. -/
theorem inventory_ledger (T : Int) (p : Int → Bool) (ds : List Int) :
    (ds.map (selected p)).sum + (ds.map (prefixWeight T)).sum =
      (ds.map (thresholdCharge T p)).sum + (ds.map (transport T p)).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := pointwise_ledger T d p
    omega

/-- A total bound on the selected distance lengths becomes a transport bound. -/
theorem transport_budget (T limit : Int) (p : Int → Bool) (ds : List Int)
    (h : (ds.map (selected p)).sum ≤ limit) :
    (ds.map (transport T p)).sum + (ds.map (thresholdCharge T p)).sum ≤
      limit + (ds.map (prefixWeight T)).sum := by
  have he := inventory_ledger T p ds
  omega

/-- All rank-two pair distances are sums of consecutive elementary gaps. -/
def twoSteps : List Nat → List Nat
  | [] => []
  | [_] => []
  | a :: b :: tail => (a + b) :: twoSteps (b :: tail)

theorem twoSteps_head_bound (a : Nat) (tail : List Nat) :
    (twoSteps (a :: tail)).sum + a ≤ 2 * (a :: tail).sum := by
  induction tail generalizing a with
  | nil => simp [twoSteps] <;> omega
  | cons b tail ih =>
    have h := ih b
    change a + b + (twoSteps (b :: tail)).sum + a ≤
      2 * (a + (b :: tail).sum)
    omega

/-- Rank one and rank two together cost at most three times the span. -/
theorem rank_two_budget (gaps : List Nat) :
    gaps.sum + (twoSteps gaps).sum ≤ 3 * gaps.sum := by
  cases gaps with
  | nil => simp [twoSteps]
  | cons a tail =>
    have h := twoSteps_head_bound a tail
    omega

/-- Four different gaps from the first four positive integers cannot
have distinct adjacent two-step distances disjoint from the gaps.
This checks an arithmetic compatibility obstruction, not an asymptotic bound. -/
theorem four_gap_obstruction (a b c d : Nat)
    (ha : 1 ≤ a ∧ a ≤ 4) (hb : 1 ≤ b ∧ b ≤ 4)
    (hc : 1 ≤ c ∧ c ≤ 4) (hd : 1 ≤ d ∧ d ≤ 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h₁ : 4 < a + b) (h₂ : 4 < b + c) (h₃ : 4 < c + d)
    (hne : a + b ≠ c + d) : False := by
  omega

end SidonLagOwnership

#print axioms SidonLagOwnership.pointwise_ledger
#print axioms SidonLagOwnership.inventory_ledger
#print axioms SidonLagOwnership.transport_budget
#print axioms SidonLagOwnership.twoSteps_head_bound
#print axioms SidonLagOwnership.rank_two_budget
#print axioms SidonLagOwnership.four_gap_obstruction

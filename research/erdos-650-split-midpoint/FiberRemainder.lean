/- Integer remainder in the four-by-four outer-grid collision budget.
s,d,t,q count occupied difference fibers of sizes 1,2,3,4.
This file proves the finite arithmetic statement only. The transport from
actual Finset fibers to these counts is not claimed here. -/
import Init
set_option warningAsError true
namespace Erdos650Split

/-- Sixteen cells in at least eleven occupied fibers, each of size at most
four, contribute at most eighteen ordered collisions. -/
theorem four_fiber_budget (s d t q : Nat)
    (hcells : s + 2*d + 3*t + 4*q = 16)
    (hvalues : 11 ≤ s + d + t + q) :
    2*d + 6*t + 12*q ≤ 18 := by
  have hexcess : d + 2*t + 3*q ≤ 5 := by omega
  have hq : q ≤ 1 := by omega
  by_cases hz : q = 0
  · have ht : t ≤ 2 := by omega
    omega
  · have hqone : q = 1 := by omega
    have ht : t ≤ 1 := by omega
    omega

/-- One four-fold and one three-fold fiber attain the abstract bound. -/
theorem four_fiber_sharp :
    9 + 2*0 + 3*1 + 4*1 = 16 ∧
    11 ≤ 9 + 0 + 1 + 1 ∧
    2*0 + 6*1 + 12*1 = 18 := by decide

/-- Ten occupied fibers do not suffice: two four-fold fibers already
produce twenty-four collisions. -/
theorem ten_values_falsifier :
    8 + 2*0 + 3*0 + 4*2 = 16 ∧
    10 ≤ 8 + 0 + 0 + 2 ∧
    2*0 + 6*0 + 12*2 = 24 ∧
    ¬ (2*0 + 6*0 + 12*2 ≤ 18) := by decide

/-- The existing q=2 midpoint lower bound for eleven rows and at most
four midpoint marks contradicts the refined upper bound. -/
theorem eleven_midpoint_contradiction (s d t q : Nat)
    (hcells : s + 2*d + 3*t + 4*q = 16)
    (hvalues : 11 ≤ s + d + t + q)
    (hlower : 4*11 ≤ 2*d + 6*t + 12*q + 6*4) : False := by
  have hupper := four_fiber_budget s d t q hcells hvalues
  omega

#print axioms four_fiber_budget
#print axioms four_fiber_sharp
#print axioms ten_values_falsifier
#print axioms eleven_midpoint_contradiction
end Erdos650Split

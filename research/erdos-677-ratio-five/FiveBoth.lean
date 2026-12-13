import FiveTriple

namespace Seven.Gap.Row

/-- Test both directions with the same normalized divisor and position
conventions as the forward grid. Swapping starts swaps q and p. -/
def balanced (n m : Nat) : Bool :=
  let q := denominator n m
  let cols : List Nat := [1,2,3,4,5,6,7]
  let cells := ([2,6].map (fun i => cols.map (cell n m i))).flatten
  decide (q ∣ M m 7 ∧ cells.foldl Nat.lcm 1 = q) &&
    cells.all (fun d => decide (d^2 ≤ 3000*(n+4) ∧
      ¬ q ∣ (n+2)^2*d ∧ ¬ q ∣ (n+6)^2*d))

set_option maxHeartbeats 4000000 in
/-- Both grids can split on one actual pair even with the correct periodic
correction. These conditions alone cannot imply a contradiction. -/
theorem twoWayControl :
    let n : Nat := 62826
    let m : Nat := 80338
    n+7 ≤ m ∧ m+4 ≤ 2*(n+4) ∧ D (m%60) 7 = 5*D (n%60) 7 ∧
    common n m = 1056 ∧ denominator n m = 2*7*17*113*139 ∧
    denominator m n = 5*11*13*83*103 ∧
    balanced n m = true ∧ balanced m n = true ∧
    P m 7 ≠ 5*P n 7 ∧ M m 7 ≠ M n 7 := by
  decide +kernel

#print axioms twoWayControl
end Seven.Gap.Row

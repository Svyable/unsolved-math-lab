import Lean
set_option warningAsError true
namespace SidonFangStress

/-- Lift a histogram bin into nonnegative missing and repeated charges. -/
def hole (r : Nat) : Nat := 1 - r
def excess (r : Nat) : Nat := r - 1

theorem bin_balance (r : Nat) : r + hole r = 1 + excess r := by
  unfold hole excess
  omega

theorem zero_excess_iff (r : Nat) : excess r = 0 ↔ r ≤ 1 := by
  unfold excess
  omega

/-- Averaging a missing bin and a repeated bin can hide both defects. -/
theorem cancellation_control :
    (0 : Nat) + 2 = 2 ∧ hole 0 + hole 2 = 1 ∧ excess 0 + excess 2 = 1 := by decide

def differences (a : List Nat) : List Nat :=
  a.flatMap fun x => (a.filter fun y => x < y).map fun y => y - x

def count (a : List Nat) (d : Nat) : Nat :=
  (differences a).count d

def leftOffsets (a : List Nat) (w : Nat) : List Nat :=
  (a.filter fun x => x ≤ w).map fun x => 2*x+1

def rightOffsets (a : List Nat) (N w : Nat) : List Nat :=
  (a.filter fun x => N-1-w ≤ x).map fun x => 2*(N-1-x)+1

def shell (a : List Nat) : Nat :=
  (a.map fun x => (a.filter fun y => 2*y>x && y≤x).length).foldl max 0

def stripTest (a : List Nat) (N w : Nat) : Bool :=
  let l := leftOffsets a w
  let r := rightOffsets a N w
  let i := ((differences l) ++ (differences r)).map (· / 2)
  let c := l.flatMap fun x => r.map fun y => (x+y)/2
  let e := (c.filter fun d => !i.contains d).length
  let k := max (shell l) (shell r)
  let delta := max l.length r.length - min l.length r.length
  decide (i.Nodup ∧ c.Nodup ∧ k*k ≤ 2*e+delta*delta) &&
    c.all (fun d => count a d ≤ 1)

def control : List Nat := [0,2,5,7,13]

theorem control_not_sidon : count control 2 = 2 ∧ count control 5 = 2 := by decide

theorem control_ap_free :
    control.all (fun x => control.all (fun y => !(x<y && control.contains (2*y-x)))) = true := by decide

theorem all_symmetric_strips_pass :
    (List.range 7).all (fun w => stripTest control 14 w) = true := by decide

theorem nonvacuous_strip :
    (leftOffsets control 6).length = 3 ∧ (rightOffsets control 14 6).length = 2 := by decide

#print axioms bin_balance
#print axioms zero_excess_iff
#print axioms cancellation_control
#print axioms control_not_sidon
#print axioms control_ap_free
#print axioms all_symmetric_strips_pass
#print axioms nonvacuous_strip
end SidonFangStress

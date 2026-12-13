import Init

set_option autoImplicit false

namespace Erdos677.Seven

/-- Number of multiples of d in n+1,...,n+7. -/
def layer (d n : Nat) : Nat := (n + 7) / d - n / d

/-- Product/LCM correction predicted by the prime-power layer formula.
The identification with the actual LCM is not asserted by this file. -/
def defect (n : Nat) : Nat :=
  2 ^ (layer 2 n + layer 4 n - 2) *
  3 ^ (layer 3 n - 1) * 5 ^ (layer 5 n - 1)

theorem defect_periodic (n : Nat) : defect (n+60) = defect n := by
  have h2 : layer 2 (n+60) = layer 2 n := by unfold layer; omega
  have h3 : layer 3 (n+60) = layer 3 n := by unfold layer; omega
  have h4 : layer 4 (n+60) = layer 4 n := by unfold layer; omega
  have h5 : layer 5 (n+60) = layer 5 n := by unfold layer; omega
  simp only [defect, h2, h3, h4, h5]

def values : List Nat := [12,24,36,48,60,72,120,144,180,240,360,720]

def ratios : List (Nat × Nat) :=
  [(5,6),(4,5),(3,4),(2,3),(3,5),(1,2),(5,12),(2,5),
   (1,3),(3,10),(4,15),(1,4),(1,5),(1,6),(3,20),(2,15),
   (1,10),(1,12),(1,15),(1,20),(1,30),(1,60)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem defect_table : (List.range 60).all (fun n => values.contains (defect n)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ratio_table :
    values.all (fun a => values.all (fun b =>
      if a < b then ratios.any (fun r => b*r.1 == a*r.2) else true)) = true := by
  decide

/-- The seven consecutive shifts cover every residue for d≤7. This
is the local ingredient of the CRT obstruction in the accompanying note. -/
theorem root_cover (d r : Nat) (hd : 0 < d) (hd7 : d ≤ 7) (hr : r < d) :
    ∃ i : Nat, 1 ≤ i ∧ i ≤ 7 ∧ d ∣ r+i := by
  refine ⟨d-r, by omega, by omega, ?_⟩
  have h : r + (d-r) = d := by omega
  simpa only [h] using Nat.dvd_refl d

#print axioms defect_periodic
#print axioms defect_table
#print axioms ratio_table
#print axioms root_cover

end Erdos677.Seven

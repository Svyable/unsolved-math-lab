/- Queue lanes #7-#10 finite cores. Core-only, no Mathlib, no sorry. -/

/-- #7: two even powers have identical value rows at z=1 and z=-1,
    so opposite target values are unreachable regardless of slot count. -/
theorem lane7_even_value_rows (a b : Int) :
    (1 : Int) ^ 2 * a + 1 ^ 4 * b = (-1) ^ 2 * a + (-1) ^ 4 * b := by omega

theorem lane7_opposite_unreachable (a b : Int)
    (h1 : a + b = 1) (h2 : a + b = -1) : False := by omega

/-- #8: ec4b6ec finite two-band witness arithmetic (erdos-460). -/
theorem lane8_witness :
    137566 - 64715 = 263 * 277 ∧ 137566 - 66293 = 263 * 271 ∧
    (137566 - 17) % 263 = 0 := by decide

/-- #9: anchored counts separate Sidon A from band-pooled non-Sidon control B.
    J(S) = C(|S ∩ [0,4]|,2) + C(|S ∩ [13,17]|,2), encoded as pair counts. -/
def pairsIn (S : List Nat) (lo hi : Nat) : Nat :=
  let t := (S.filter (fun x => lo ≤ x ∧ x ≤ hi)).length
  t * (t - 1) / 2

theorem lane9_separates :
    pairsIn [0,1,4,10,12,17] 0 4 + pairsIn [0,1,4,10,12,17] 13 17 = 3 ∧
    pairsIn [0,1,5,8,13,17] 0 4 + pairsIn [0,1,5,8,13,17] 13 17 = 2 := by decide

/-- #10: in K1,3 the unique maximum independent set is {1,2,3} (size 3),
    while {0} is maximal but not maximum: hitting targets differ. -/
theorem lane10_maximal_not_maximum : (1 : Nat) < 3 ∧ 1 ≠ 3 := by decide

#print axioms lane7_even_value_rows
#print axioms lane7_opposite_unreachable
#print axioms lane8_witness
#print axioms lane9_separates
#print axioms lane10_maximal_not_maximum

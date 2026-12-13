import SevenLcmBridge

set_option autoImplicit false

namespace Erdos677.Seven

theorem blockProduct_pos (n k : Nat) : 0 < blockProduct n k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    exact Nat.mul_pos ih (by omega)

theorem blockProduct_mono (n m : Nat) (hnm : n ≤ m) :
    ∀ k, blockProduct n k ≤ blockProduct m k := by
  intro k
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    exact Nat.mul_le_mul ih (by omega)

theorem blockProduct_strict (n m k : Nat) (hnm : n < m) (hk : 0 < k) :
    blockProduct n k < blockProduct m k := by
  cases k with
  | zero => omega
  | succ k =>
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left (by omega) (blockProduct_pos n k))
      (Nat.mul_le_mul_right (m+k+1) (blockProduct_mono n m (by omega) k))

theorem collision_defect_strict (n m : Nat) (hnm : n < m)
    (hc : blockLcm n 7 = blockLcm m 7) : defect n < defect m := by
  have h := blockProduct_strict n m 7 hnm (by decide)
  rw [product_eq_defect_mul_lcm, product_eq_defect_mul_lcm, hc] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem same_defect_no_collision (n m : Nat) (hnm : n < m)
    (hd : defect n = defect m) : blockLcm n 7 ≠ blockLcm m 7 := by
  intro hc
  have h := collision_defect_strict n m hnm hc
  omega

theorem ratio_of_values (a b : Nat) (ha : a ∈ values) (hb : b ∈ values) (hab : a < b) :
    ∃ r : Nat × Nat, r ∈ ratios ∧ b*r.1 = a*r.2 := by
  have h1 := List.all_eq_true.mp ratio_table a ha
  have h2 := List.all_eq_true.mp h1 b hb
  have h3 : ratios.any (fun r => b*r.1 == a*r.2) = true := by
    simpa only [ite_eq_left hab] using h2
  obtain ⟨r, hr, heq⟩ := List.any_eq_true.mp h3
  exact ⟨r, hr, beq_iff_eq.mp heq⟩

/-- Every actual collision of two disjoint seven-term intervals belongs
to one of the twenty-two listed rational product ratios. -/
theorem disjoint_collision_ratio (n m : Nat) (hd : n+7 ≤ m)
    (hc : blockLcm n 7 = blockLcm m 7) :
    ∃ r : Nat × Nat, r ∈ ratios ∧
      defect m * r.1 = defect n * r.2 ∧
      blockProduct m 7 * r.1 = blockProduct n 7 * r.2 := by
  obtain ⟨r, hr, heq⟩ := ratio_of_values (defect n) (defect m)
    (defect_mem_values n) (defect_mem_values m)
    (collision_defect_strict n m (by omega) hc)
  refine ⟨r, hr, heq, ?_⟩
  rw [product_eq_defect_mul_lcm, product_eq_defect_mul_lcm, hc]
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    congrArg (fun a => a * blockLcm m 7) heq


#print axioms blockProduct_strict
#print axioms collision_defect_strict
#print axioms same_defect_no_collision
#print axioms disjoint_collision_ratio

end Erdos677.Seven

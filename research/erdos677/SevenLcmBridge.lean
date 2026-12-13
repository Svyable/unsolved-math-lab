import SevenPeriod60

set_option autoImplicit false

namespace Erdos677.Seven

/-- GCD distributes over LCM; derived from Lean core coprime decompositions. -/
theorem gcd_lcm_distrib (a b c : Nat) :
    Nat.gcd a (Nat.lcm b c) = Nat.lcm (Nat.gcd a b) (Nat.gcd a c) := by
  have aux (u v w z d : Nat) (huv : Nat.Coprime u v) (hwz : Nat.Coprime w z) :
      Nat.gcd (w*d) (Nat.lcm (u*(z*d)) (v*(z*d))) =
        Nat.lcm (Nat.gcd (w*d) (u*(z*d))) (Nat.gcd (w*d) (v*(z*d))) := by
    have h1 : Nat.lcm u v = u*v := by
      simp only [Nat.lcm_eq_mul_div, huv.gcd_eq_one, Nat.div_one]
    have h2 : Nat.lcm (Nat.gcd w u) (Nat.gcd w v) = Nat.gcd w u * Nat.gcd w v := by
      simp only [Nat.lcm_eq_mul_div, (huv.gcd_both w w).gcd_eq_one, Nat.div_one]
    rw [Nat.lcm_mul_right, h1]
    simp only [← Nat.mul_assoc, Nat.gcd_mul_right]
    rw [hwz.symm.gcd_mul_right_cancel_right, hwz.symm.gcd_mul_right_cancel_right,
      hwz.symm.gcd_mul_right_cancel_right, Nat.lcm_mul_right, h2, huv.gcd_mul]
  obtain ⟨u, v, huv, hb, hc⟩ := Nat.exists_coprime b c
  obtain ⟨w, z, hwz, ha, hg⟩ := Nat.exists_coprime a (Nat.gcd b c)
  simpa only [← hg, ← ha, ← hb, ← hc] using
    aux u v w z (Nat.gcd a (Nat.gcd b c)) huv hwz

theorem lcm_gcd_distrib (a b c : Nat) :
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  rw [Nat.gcd_comm (Nat.lcm a b), gcd_lcm_distrib,
    Nat.gcd_comm c a, Nat.gcd_comm c b]

/-- Product of the actual consecutive interval n+1,...,n+k. -/
def blockProduct (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => blockProduct n k * (n+k+1)

/-- LCM of the actual consecutive interval n+1,...,n+k. -/
def blockLcm (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => Nat.lcm (blockLcm n k) (n+k+1)

/-- Exact factors lost when the next term is joined to the previous LCM. -/
def correction (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => correction n k * Nat.gcd (blockLcm n k) (n+k+1)

theorem blockLcm_dvd_iff (n k d : Nat) :
    blockLcm n k ∣ d ↔ ∀ i, 1 ≤ i → i ≤ k → n+i ∣ d := by
  induction k with
  | zero =>
    constructor
    · intro _ i hi hik
      omega
    · intro _
      exact Nat.one_dvd d
  | succ k ih =>
    rw [blockLcm, Nat.lcm_dvd_iff, ih]
    constructor
    · rintro ⟨hprev, hlast⟩ i hi hik
      by_cases hle : i ≤ k
      · exact hprev i hi hle
      · have heq : i = k+1 := by omega
        subst i
        simpa only [Nat.add_assoc] using hlast
    · intro h
      constructor
      · exact fun i hi hik => h i hi (by omega)
      · simpa only [Nat.add_assoc] using h (k+1) (by omega) (by omega)

theorem product_eq_correction_mul_lcm (n k : Nat) :
    blockProduct n k = correction n k * blockLcm n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [blockProduct, correction, blockLcm, Nat.mul_assoc, Nat.gcd_mul_lcm]
    rw [← Nat.mul_assoc, ← ih]

/-- Every nonzero distance between two of the seven shifts divides 60. -/
theorem pairwise_gcd_periodic (n i j : Nat) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 7) :
    Nat.gcd (n+60+i) (n+60+j) = Nat.gcd (n+i) (n+j) := by
  have hd : j-i = 1 ∨ j-i = 2 ∨ j-i = 3 ∨ j-i = 4 ∨ j-i = 5 ∨ j-i = 6 := by omega
  have hd60 : j-i ∣ 60 := by
    rcases hd with h | h | h | h | h | h <;> rw [h] <;> decide
  have reduce (x : Nat) : Nat.gcd (x+i) (x+j) = Nat.gcd (x+i) (j-i) := by
    rw [show x+j = (x+i)+(j-i) by omega, Nat.gcd_self_add_right]
  rw [reduce (n+60), reduce n]
  rw [show n+60+i = (n+i)+60 by omega]
  exact Nat.gcd_add_right_left_of_dvd (n+i) hd60

theorem gcd_block_periodic (n t : Nat) :
    ∀ k, k < t → t ≤ 7 →
      Nat.gcd (blockLcm (n+60) k) (n+60+t) = Nat.gcd (blockLcm n k) (n+t) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    simp only [blockLcm, Nat.gcd_one_left]
  | succ k ih =>
    intro hkt ht
    simp only [blockLcm, lcm_gcd_distrib]
    rw [ih (by omega) ht]
    have h := pairwise_gcd_periodic n (k+1) t (by omega) hkt ht
    simpa only [Nat.add_assoc] using congrArg (Nat.lcm (Nat.gcd (blockLcm n k) (n+t))) h

theorem correction_periodic (n : Nat) :
    ∀ k, k ≤ 7 → correction (n+60) k = correction n k := by
  intro k
  induction k with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro hk
    simp only [correction, ih (by omega)]
    have h := gcd_block_periodic n (k+1) k (by omega) hk
    simpa only [Nat.add_assoc] using congrArg (fun a => correction n k * a) h

theorem periodic_reduce (f : Nat → Nat) (hf : ∀ n, f (n+60) = f n) (n : Nat) :
    f n = f (n%60) := by
  have hadd (r q : Nat) : f (r+q*60) = f r := by
    induction q with
    | zero => simp only [Nat.zero_mul, Nat.add_zero]
    | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hf, ih]
  calc
    f n = f (n%60 + (n/60)*60) := congrArg f (by omega)
    _ = f (n%60) := hadd _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Kernel evaluation compares the actual GCD recurrence and the four
prime-power layer expression on one complete period. -/
theorem correction_table : ∀ r : Fin 60, correction r.val 7 = defect r.val := by
  decide

theorem correction_eq_defect (n : Nat) : correction n 7 = defect n := by
  calc
    correction n 7 = correction (n%60) 7 :=
      periodic_reduce (fun x => correction x 7) (fun x => correction_periodic x 7 (by decide)) n
    _ = defect (n%60) := correction_table ⟨n%60, Nat.mod_lt n (by decide)⟩
    _ = defect n := (periodic_reduce defect defect_periodic n).symm

/-- Exact transport to the actual length-seven product and LCM. -/
theorem product_eq_defect_mul_lcm (n : Nat) :
    blockProduct n 7 = defect n * blockLcm n 7 := by
  rw [product_eq_correction_mul_lcm, correction_eq_defect]

theorem defect_pos (n : Nat) : 0 < defect n := by
  unfold defect
  exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (Nat.pow_pos (by decide))

theorem collision_iff (n m : Nat) :
    blockLcm n 7 = blockLcm m 7 ↔
      blockProduct n 7 * defect m = blockProduct m 7 * defect n := by
  rw [product_eq_defect_mul_lcm, product_eq_defect_mul_lcm]
  constructor
  · intro h
    rw [h]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (defect_pos n) (defect_pos m))
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem values_semantic_table : ∀ r : Fin 60, defect r.val ∈ values := by
  decide

theorem defect_mem_values (n : Nat) : defect n ∈ values := by
  rw [periodic_reduce defect defect_periodic n]
  exact values_semantic_table ⟨n%60, Nat.mod_lt n (by decide)⟩

theorem nonvacuous_boundary :
    blockLcm 0 7 = 420 ∧ blockProduct 0 7 = 5040 ∧ defect 0 = 12 := by decide

theorem period_thirty_falsifier : defect 30 ≠ defect 0 := by decide

theorem length_eight_falsifier :
    blockProduct 0 8 ≠ defect 0 * blockLcm 0 8 := by decide

#print axioms gcd_lcm_distrib
#print axioms blockLcm_dvd_iff
#print axioms product_eq_correction_mul_lcm
#print axioms pairwise_gcd_periodic
#print axioms correction_periodic
#print axioms correction_table
#print axioms correction_eq_defect
#print axioms product_eq_defect_mul_lcm
#print axioms defect_pos
#print axioms collision_iff
#print axioms defect_mem_values
#print axioms nonvacuous_boundary
#print axioms period_thirty_falsifier
#print axioms length_eight_falsifier

end Erdos677.Seven

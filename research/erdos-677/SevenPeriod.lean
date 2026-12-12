import BlockLcm
import GcdDistributivity

/-!
# Exact period-60 correction for length-seven block LCMs

The correction is defined from the actual LCM insertion gcds. Its identity
with product / LCM and its universal period are proved before finite tables.
This formalizes elementary correction-factor mathematics, and does not
resolve the 22 remaining Diophantine ratio equations.
-/

namespace Erdos677

def blockProduct : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, n => blockProduct k n * (n + 1 + k)

def blockCorrection : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, n => blockCorrection k n * Nat.gcd (blockLcm k n) (n + 1 + k)

theorem blockLcm_succ (k n : Nat) :
    blockLcm (k + 1) n = Nat.lcm (blockLcm k n) (n + 1 + k) := by
  simp [blockLcm, List.range_succ, List.foldl_append]

theorem blockLcm_positive (k n : Nat) : 0 < blockLcm k n := by
  induction k with
  | zero => simp [blockLcm]
  | succ k ih =>
    rw [blockLcm_succ]
    exact Nat.lcm_pos ih (by omega)

theorem blockCorrection_positive (k n : Nat) : 0 < blockCorrection k n := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    exact Nat.mul_pos ih (Nat.gcd_pos_of_pos_right _ (by omega))

theorem blockProduct_eq_lcm_mul_correction (k n : Nat) :
    blockProduct k n = blockLcm k n * blockCorrection k n := by
  induction k with
  | zero => simp [blockProduct, blockLcm, blockCorrection]
  | succ k ih =>
    rw [blockProduct, ih, blockLcm_succ, blockCorrection]
    calc
      blockLcm k n * blockCorrection k n * (n + 1 + k) =
          (blockLcm k n * (n + 1 + k)) * blockCorrection k n := by ac_rfl
      _ = (Nat.lcm (blockLcm k n) (n + 1 + k) *
            Nat.gcd (blockLcm k n) (n + 1 + k)) * blockCorrection k n := by
        rw [Nat.lcm_mul_gcd]
      _ = _ := by ac_rfl

theorem blockCorrection_eq_quotient (k n : Nat) :
    blockCorrection k n = blockProduct k n / blockLcm k n := by
  rw [blockProduct_eq_lcm_mul_correction]
  exact (Nat.mul_div_cancel_left _ (blockLcm_positive k n)).symm

private theorem small_dvd_sixty (d : Nat) (hd : 0 < d) (hb : d ≤ 6) :
    d ∣ 60 := by
  have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Pairwise gcds in seven terms see only differences 1 through 6. -/
theorem pair_gcd_mod_sixty (n i j : Nat) (hij : i < j) (hj : j ≤ 6) :
    Nat.gcd (n + 1 + i) (n + 1 + j) =
      Nat.gcd (n % 60 + 1 + i) (n % 60 + 1 + j) := by
  have hsub : n + 1 + j = (j - i) + (n + 1 + i) := by omega
  have hsub' : n % 60 + 1 + j = (j - i) + (n % 60 + 1 + i) := by omega
  rw [hsub, hsub', Nat.gcd_add_self_right, Nat.gcd_add_self_right]
  have hd : j - i ∣ 60 := small_dvd_sixty _ (by omega) (by omega)
  have hm : (n + 1 + i) % (j - i) = (n % 60 + 1 + i) % (j - i) := by
    rw [Nat.add_mod (n + 1) i (j - i), Nat.add_mod (n % 60 + 1) i (j - i),
      Nat.add_mod n 1 (j - i), Nat.add_mod (n % 60) 1 (j - i),
      Nat.mod_mod_of_dvd n hd]
  calc
    Nat.gcd (n + 1 + i) (j - i) = Nat.gcd (j - i) (n + 1 + i) := Nat.gcd_comm _ _
    _ = Nat.gcd ((n + 1 + i) % (j - i)) (j - i) := Nat.gcd_rec _ _
    _ = Nat.gcd ((n % 60 + 1 + i) % (j - i)) (j - i) :=
      congrArg (fun x => Nat.gcd x (j - i)) hm
    _ = Nat.gcd (j - i) (n % 60 + 1 + i) := (Nat.gcd_rec _ _).symm
    _ = Nat.gcd (n % 60 + 1 + i) (j - i) := Nat.gcd_comm _ _

private theorem prefix_gcd_mod_sixty (n k j : Nat) (hk : k ≤ j) (hj : j ≤ 6) :
    Nat.gcd (blockLcm k n) (n + 1 + j) =
      Nat.gcd (blockLcm k (n % 60)) (n % 60 + 1 + j) := by
  induction k with
  | zero => simp [blockLcm]
  | succ k ih =>
    rw [blockLcm_succ, blockLcm_succ, gcd_lcm_distrib, gcd_lcm_distrib,
      ih (by omega), pair_gcd_mod_sixty n k j (by omega) hj]

/-- A universal theorem about the actual correction, not a finite conjecture. -/
theorem blockCorrection_mod_sixty (k n : Nat) (hk : k ≤ 7) :
    blockCorrection k n = blockCorrection k (n % 60) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blockCorrection, blockCorrection, ih (by omega),
      prefix_gcd_mod_sixty n k k (by omega) (by omega)]

theorem correction_seven_period (n : Nat) :
    blockCorrection 7 (n + 60) = blockCorrection 7 n := by
  rw [blockCorrection_mod_sixty 7 (n + 60) (by decide),
    blockCorrection_mod_sixty 7 n (by decide)]
  simp

def correctionSevenTable : Array Nat :=
  #[12, 48, 72, 240, 60, 144, 24, 48, 180, 240, 24, 144,
    12, 240, 360, 48, 12, 144, 120, 240, 36, 48, 24, 720,
    60, 48, 72, 48, 60, 720, 24, 48, 36, 240, 120, 144,
    12, 48, 360, 240, 12, 144, 24, 240, 180, 48, 24, 144,
    60, 240, 72, 48, 12, 720, 120, 48, 36, 48, 120, 720]

set_option maxRecDepth 100000 in
theorem correction_seven_table :
    ∀ r : Fin 60, blockCorrection 7 r.val = correctionSevenTable[r.val]! := by decide

theorem correction_seven_table_all (n : Nat) :
    blockCorrection 7 n = correctionSevenTable[n % 60]! := by
  rw [blockCorrection_mod_sixty 7 n (by decide)]
  exact correction_seven_table ⟨n % 60, Nat.mod_lt n (by decide)⟩

theorem blockProduct_positive (k n : Nat) : 0 < blockProduct k n := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih (by omega)

private theorem blockProduct_succ_strict (k n m : Nat) (hnm : n < m) :
    blockProduct (k + 1) n < blockProduct (k + 1) m := by
  induction k with
  | zero =>
    simp only [blockProduct, Nat.one_mul]
    omega
  | succ k ih =>
    exact Nat.mul_lt_mul_of_lt_of_lt ih (by omega)

theorem blockProduct_strictMono (k n m : Nat) (hk : 0 < k) (hnm : n < m) :
    blockProduct k n < blockProduct k m := by
  cases k with
  | zero => omega
  | succ k => exact blockProduct_succ_strict k n m hnm

/-- Exact equivalence with no outside number-theoretic premise. -/
theorem collision_iff_product_equation (k n m : Nat) :
    blockLcm k m = blockLcm k n ↔
      blockCorrection k n * blockProduct k m =
        blockCorrection k m * blockProduct k n := by
  rw [blockProduct_eq_lcm_mul_correction, blockProduct_eq_lcm_mul_correction]
  have hn := blockCorrection_positive k n
  have hm := blockCorrection_positive k m
  constructor
  · intro h
    rw [h]
    ac_rfl
  · intro h
    have h' : blockLcm k m * (blockCorrection k n * blockCorrection k m) =
        blockLcm k n * (blockCorrection k n * blockCorrection k m) := by
      calc
        _ = blockCorrection k n * (blockLcm k m * blockCorrection k m) := by ac_rfl
        _ = blockCorrection k m * (blockLcm k n * blockCorrection k n) := h
        _ = _ := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hn hm) h'

/-- This excludes infinite families, not merely starts below a search bound. -/
theorem correction_nonincrease_excludes (k n m : Nat) (hk : 0 < k) (hnm : n < m)
    (hd : blockCorrection k m ≤ blockCorrection k n) :
    blockLcm k m ≠ blockLcm k n := by
  intro h
  have hp := blockProduct_strictMono k n m hk hnm
  have hle : blockProduct k m ≤ blockProduct k n := by
    rw [blockProduct_eq_lcm_mul_correction, blockProduct_eq_lcm_mul_correction, h]
    exact Nat.mul_le_mul_left _ hd
  omega

theorem same_residue_excludes (n m : Nat) (hnm : n < m)
    (hr : n % 60 = m % 60) : blockLcm 7 m ≠ blockLcm 7 n := by
  apply correction_nonincrease_excludes 7 n m (by decide) hnm
  exact Nat.le_of_eq (by
    rw [blockCorrection_mod_sixty 7 n (by decide),
      blockCorrection_mod_sixty 7 m (by decide), hr])

set_option maxRecDepth 100000 in
theorem correction_seven_le (n : Nat) : blockCorrection 7 n ≤ 720 := by
  have h : ∀ r : Fin 60, blockCorrection 7 r.val ≤ 720 := by decide
  rw [blockCorrection_mod_sixty 7 n (by decide)]
  exact h ⟨n % 60, Nat.mod_lt n (by decide)⟩

theorem maximal_residue_excludes (n m : Nat) (hnm : n < m)
    (hr : n % 60 = 23 ∨ n % 60 = 29 ∨ n % 60 = 53 ∨ n % 60 = 59) :
    blockLcm 7 m ≠ blockLcm 7 n := by
  apply correction_nonincrease_excludes 7 n m (by decide) hnm
  have hn : blockCorrection 7 n = 720 := by
    rw [blockCorrection_mod_sixty 7 n (by decide)]
    rcases hr with h | h | h | h <;> rw [h] <;> decide
  rw [hn]
  exact correction_seven_le m

def correctionSevenValues : Array Nat :=
  #[12, 24, 36, 48, 60, 72, 120, 144, 180, 240, 360, 720]

def reducedRatio (u v : Nat) : Nat × Nat :=
  (u / Nat.gcd u v, v / Nat.gcd u v)

def sevenRatios : List (Nat × Nat) :=
  [(5,6), (4,5), (3,4), (2,3), (3,5), (1,2), (5,12), (2,5),
   (1,3), (3,10), (4,15), (1,4), (1,5), (1,6), (3,20), (2,15),
   (1,10), (1,12), (1,15), (1,20), (1,30), (1,60)]

set_option maxRecDepth 100000 in
private theorem correction_value_index :
    ∀ r : Fin 60, ∃ j : Fin 12,
      blockCorrection 7 r.val = correctionSevenValues[j.val]! := by decide

set_option maxRecDepth 100000 in
private theorem ratio_table :
    ∀ i j : Fin 12,
      correctionSevenValues[i.val]! < correctionSevenValues[j.val]! →
      reducedRatio correctionSevenValues[i.val]! correctionSevenValues[j.val]! ∈ sevenRatios := by
  decide

theorem collision_ratio_list (n m : Nat) (hnm : n < m)
    (heq : blockLcm 7 m = blockLcm 7 n) :
    reducedRatio (blockCorrection 7 n) (blockCorrection 7 m) ∈ sevenRatios := by
  have hd : blockCorrection 7 n < blockCorrection 7 m := by
    by_cases h : blockCorrection 7 n < blockCorrection 7 m
    · exact h
    · exact False.elim ((correction_nonincrease_excludes 7 n m (by decide) hnm (by omega)) heq)
  obtain ⟨i, hi⟩ := correction_value_index ⟨n % 60, Nat.mod_lt n (by decide)⟩
  obtain ⟨j, hj⟩ := correction_value_index ⟨m % 60, Nat.mod_lt m (by decide)⟩
  have hn : blockCorrection 7 n = correctionSevenValues[i.val]! :=
    (blockCorrection_mod_sixty 7 n (by decide)).trans hi
  have hm : blockCorrection 7 m = correctionSevenValues[j.val]! :=
    (blockCorrection_mod_sixty 7 m (by decide)).trans hj
  rw [hn, hm] at hd ⊢
  exact ratio_table i j hd

theorem collision_reduced_product_equation (k n m : Nat)
    (heq : blockLcm k m = blockLcm k n) :
    (reducedRatio (blockCorrection k n) (blockCorrection k m)).1 * blockProduct k m =
      (reducedRatio (blockCorrection k n) (blockCorrection k m)).2 * blockProduct k n := by
  let u := blockCorrection k n
  let v := blockCorrection k m
  let g := Nat.gcd u v
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left v (blockCorrection_positive k n)
  have hu : g * (u / g) = u := by rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left u v)]
  have hv : g * (v / g) = v := by rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right u v)]
  have hp := (collision_iff_product_equation k n m).mp heq
  apply Nat.eq_of_mul_eq_mul_left hgp
  change g * ((u / g) * blockProduct k m) = g * ((v / g) * blockProduct k n)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, hu, hv]
  exact hp

/-- The 22-case reduction retains the actual correction-ratio compatibility. -/
theorem collision_twenty_two_reduction (n m : Nat) (hnm : n < m)
    (heq : blockLcm 7 m = blockLcm 7 n) :
    ∃ p ∈ sevenRatios,
      p = reducedRatio (blockCorrection 7 n) (blockCorrection 7 m) ∧
      p.1 * blockProduct 7 m = p.2 * blockProduct 7 n := by
  exact ⟨_, collision_ratio_list n m hnm heq, rfl,
    collision_reduced_product_equation 7 n m heq⟩

theorem length_one_control (n : Nat) : blockLcm 1 n = n + 1 := by
  simp [blockLcm]

theorem wrong_period_control : blockCorrection 7 0 ≠ blockCorrection 7 7 := by decide
theorem overlapping_seven_control : blockLcm 7 27 = blockLcm 7 28 := by decide
theorem mixed_length_210_control : blockLcm 3 4 = blockLcm 2 13 ∧ blockLcm 3 4 = 210 := by decide
theorem mixed_length_420_control : blockLcm 4 3 = blockLcm 2 19 ∧ blockLcm 4 3 = 420 := by decide

#print axioms blockCorrection_eq_quotient
#print axioms blockCorrection_mod_sixty
#print axioms correction_seven_period
#print axioms correction_seven_table_all
#print axioms collision_iff_product_equation
#print axioms correction_nonincrease_excludes
#print axioms same_residue_excludes
#print axioms maximal_residue_excludes
#print axioms collision_twenty_two_reduction
#print axioms length_one_control
#print axioms wrong_period_control
#print axioms overlapping_seven_control
#print axioms mixed_length_210_control
#print axioms mixed_length_420_control

end Erdos677

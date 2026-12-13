import research.«erdos-677».SevenDefect

/- Exact finite certificate for the classical length-seven correction reduction.
All-input statements refer to the actual blockLcm and blockProduct definitions.
No surviving ratio equation is claimed impossible. -/
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Erdos677

/-- The correction values at residues 0 through 59, with an unused default. -/
def sevenCorrectionValue : Nat → Nat
  | 0 => 12
  | 1 => 48
  | 2 => 72
  | 3 => 240
  | 4 => 60
  | 5 => 144
  | 6 => 24
  | 7 => 48
  | 8 => 180
  | 9 => 240
  | 10 => 24
  | 11 => 144
  | 12 => 12
  | 13 => 240
  | 14 => 360
  | 15 => 48
  | 16 => 12
  | 17 => 144
  | 18 => 120
  | 19 => 240
  | 20 => 36
  | 21 => 48
  | 22 => 24
  | 23 => 720
  | 24 => 60
  | 25 => 48
  | 26 => 72
  | 27 => 48
  | 28 => 60
  | 29 => 720
  | 30 => 24
  | 31 => 48
  | 32 => 36
  | 33 => 240
  | 34 => 120
  | 35 => 144
  | 36 => 12
  | 37 => 48
  | 38 => 360
  | 39 => 240
  | 40 => 12
  | 41 => 144
  | 42 => 24
  | 43 => 240
  | 44 => 180
  | 45 => 48
  | 46 => 24
  | 47 => 144
  | 48 => 60
  | 49 => 240
  | 50 => 72
  | 51 => 48
  | 52 => 12
  | 53 => 720
  | 54 => 120
  | 55 => 48
  | 56 => 36
  | 57 => 48
  | 58 => 120
  | 59 => 720
  | _ => 0

/-- The finite table agrees with the recursively defined actual correction. -/
theorem seven_correction_table :
    ∀ r : Fin 60, blockCorrection 7 r.val = sevenCorrectionValue r.val := by
  decide

/-- All-input lookup, derived from the period theorem and the checked table. -/
theorem seven_correction_lookup (n : Nat) :
    blockCorrection 7 n = sevenCorrectionValue (n % 60) := by
  rw [correction_seven_mod]
  exact seven_correction_table ⟨n % 60, Nat.mod_lt _ (by decide)⟩

/-- Primitive numerator-denominator pairs (a,b) with correction ratio b/a. -/
def sevenRatioPair (i : Fin 22) : Nat × Nat :=
  match i.val with
  | 0 => (5, 6)
  | 1 => (4, 5)
  | 2 => (3, 4)
  | 3 => (2, 3)
  | 4 => (3, 5)
  | 5 => (1, 2)
  | 6 => (5, 12)
  | 7 => (2, 5)
  | 8 => (1, 3)
  | 9 => (3, 10)
  | 10 => (4, 15)
  | 11 => (1, 4)
  | 12 => (1, 5)
  | 13 => (1, 6)
  | 14 => (3, 20)
  | 15 => (2, 15)
  | 16 => (1, 10)
  | 17 => (1, 12)
  | 18 => (1, 15)
  | 19 => (1, 20)
  | 20 => (1, 30)
  | 21 => (1, 60)
  | _ => (0, 0)

/-- Every listed pair is positive, increasing, coprime, with product dividing 60. -/
theorem seven_ratio_pair_valid :
    ∀ i : Fin 22, let ab := sevenRatioPair i
      0 < ab.1 ∧ ab.1 < ab.2 ∧ Nat.Coprime ab.1 ab.2 ∧ ab.1 * ab.2 ∣ 60 := by
  decide

/-- Distinct list entries denote distinct rational ratios, by cross multiplication. -/
theorem seven_ratio_distinct :
    ∀ i j : Fin 22,
      (sevenRatioPair i).1 * (sevenRatioPair j).2 =
      (sevenRatioPair j).1 * (sevenRatioPair i).2 → i = j := by
  decide

/-- Every increasing correction ratio in the 60-by-60 table is listed. -/
theorem seven_finite_ratio_cover :
    ∀ r s : Fin 60, sevenCorrectionValue r.val < sevenCorrectionValue s.val →
      ∃ i : Fin 22,
        (sevenRatioPair i).1 * sevenCorrectionValue s.val =
        (sevenRatioPair i).2 * sevenCorrectionValue r.val := by
  decide

/-- Every listed ratio is realized in the correction table. This is not a collision. -/
theorem seven_finite_ratio_realized :
    ∀ i : Fin 22, ∃ r s : Fin 60,
      sevenCorrectionValue r.val < sevenCorrectionValue s.val ∧
      (sevenRatioPair i).1 * sevenCorrectionValue s.val =
      (sevenRatioPair i).2 * sevenCorrectionValue r.val := by
  decide

def sevenResiduePairs : List (Nat × Nat) :=
  (List.range 60).flatMap (fun r => (List.range 60).map (fun s => (r,s)))

/-- Exactly 1,995 ordered residue pairs are excluded by nonincreasing correction. -/
theorem seven_residue_cut_count :
    (sevenResiduePairs.filter (fun rs =>
      sevenCorrectionValue rs.2 ≤ sevenCorrectionValue rs.1)).length = 1995 := by
  decide

/-- Exactly 1,605 ordered residue pairs pass this necessary condition. -/
theorem seven_residue_survivor_count :
    (sevenResiduePairs.filter (fun rs =>
      sevenCorrectionValue rs.1 < sevenCorrectionValue rs.2)).length = 1605 := by
  decide

/-- Every actual length-seven LCM collision lands on one of the 22 product equations. -/
theorem seven_collision_ratio {n m : Nat} (hnm : n < m)
    (heq : blockLcm 7 n = blockLcm 7 m) :
    ∃ i : Fin 22, (sevenRatioPair i).1 * blockProduct 7 m =
      (sevenRatioPair i).2 * blockProduct 7 n := by
  have hlt := correction_lt_of_collision (by decide : 0 < 7) hnm heq
  rw [seven_correction_lookup, seven_correction_lookup] at hlt
  obtain ⟨i, hi⟩ := seven_finite_ratio_cover
    ⟨n % 60, Nat.mod_lt _ (by decide)⟩
    ⟨m % 60, Nat.mod_lt _ (by decide)⟩ hlt
  have hratio :
      (sevenRatioPair i).1 * blockCorrection 7 m =
      (sevenRatioPair i).2 * blockCorrection 7 n := by
    rw [seven_correction_lookup, seven_correction_lookup]
    exact hi
  refine ⟨i, ?_⟩
  rw [product_eq_lcm_mul_correction, product_eq_lcm_mul_correction, ← heq]
  calc
    (sevenRatioPair i).1 * (blockLcm 7 n * blockCorrection 7 m) =
      blockLcm 7 n * ((sevenRatioPair i).1 * blockCorrection 7 m) := by ac_rfl
    _ = blockLcm 7 n * ((sevenRatioPair i).2 * blockCorrection 7 n) := by rw [hratio]
    _ = (sevenRatioPair i).2 * (blockLcm 7 n * blockCorrection 7 n) := by ac_rfl

/-- The same reduction covers the actual disjoint-block hypothesis of #677. -/
theorem seven_disjoint_collision_ratio {n m : Nat} (hdisjoint : n + 7 ≤ m)
    (heq : blockLcm 7 n = blockLcm 7 m) :
    ∃ i : Fin 22, (sevenRatioPair i).1 * blockProduct 7 m =
      (sevenRatioPair i).2 * blockProduct 7 n :=
  seven_collision_ratio (by omega) heq

/-- Overlapping blocks can collide; dropping disjointness changes the target. -/
theorem seven_overlap_falsifier :
    blockLcm 7 27 = blockLcm 7 28 ∧ ¬ 27 + 7 ≤ 28 := by
  decide

/-- Neither 7 nor 30 is a correction period; 60 cannot be silently replaced. -/
theorem seven_short_period_falsifier :
    blockCorrection 7 7 ≠ blockCorrection 7 0 ∧
    blockCorrection 7 30 ≠ blockCorrection 7 0 := by
  decide

end Erdos677

#print axioms Erdos677.seven_correction_table
#print axioms Erdos677.seven_correction_lookup
#print axioms Erdos677.seven_ratio_pair_valid
#print axioms Erdos677.seven_ratio_distinct
#print axioms Erdos677.seven_finite_ratio_cover
#print axioms Erdos677.seven_finite_ratio_realized
#print axioms Erdos677.seven_residue_cut_count
#print axioms Erdos677.seven_residue_survivor_count
#print axioms Erdos677.seven_collision_ratio
#print axioms Erdos677.seven_disjoint_collision_ratio
#print axioms Erdos677.seven_overlap_falsifier
#print axioms Erdos677.seven_short_period_falsifier

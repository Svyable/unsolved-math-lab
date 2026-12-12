import WindowFamily
import Bands

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Critical

/-- Positive actual subset sums within radius 4pTq of their doubled mean. -/
def criticalValues (p t T q : Nat) : List Int :=
  positiveGood (actualWeights p t 0 (columnCount p t))
    (((4*p*T*q : Nat) : Int)*((4*p*T*q : Nat) : Int))

theorem criticalValues_nodup (p t T q : Nat) (ho : p % 2 = 1) :
    (criticalValues p t T q).Nodup := by
  unfold criticalValues positiveGood centralGood
  exact List.filter_sublist.nodup (List.filter_sublist.nodup
    (subsetSums_actualWeights_nodup p t (columnCount p t) ho))

theorem columnCount_dyadic_upper (p t T : Nat) (hp : 1 < p)
    (ht : t ≤ 2*T) :
    columnCount p t ≤ columnCount p T+1 := by
  by_cases hT : 0 < T
  · have hm := columnCount_mono p t (2*T) ht
    have hd := columnCount_double p T (by omega) hT
    omega
  · have hz : T = 0 := by omega
    subst T
    have htz : t = 0 := by omega
    subst t
    omega

/-- Every retained value has a concrete distinct smooth-summand witness and lies
in both the stated finite universe and the actual arithmetic center band. -/
theorem criticalValues_mem (p t T q : Nat) (hp : 1 < p) (ho : p % 2 = 1)
    (ht : t ≤ 2*T) (n : Int) (hn : n ∈ criticalValues p t T q) :
    0 < n ∧
    n ≤ (2*p*T*(columnCount p T+1) : Nat) ∧
    ShortRepresentation p n ∧
    Bands.InBand (actualWindowSum p t) ((4*p*T*q : Nat) : Int) n := by
  have hcentral : n ∈ centralGood (actualWeights p t 0 (columnCount p t))
      (((4*p*T*q : Nat) : Int)*((4*p*T*q : Nat) : Int)) :=
    (List.mem_filter.mp hn).1
  have hpos : 0 < n := by
    simpa using (List.mem_filter.mp hn).2
  have hsub : n ∈ subsetSums (actualWeights p t 0 (columnCount p t)) :=
    (List.mem_filter.mp hcentral).1
  have hb := positiveGood_band (actualWeights p t 0 (columnCount p t))
    ((4*p*T*q : Nat) : Int) n (Int.natCast_nonneg _) hn
  rw [total_full_actualWeights] at hb
  exact ⟨hpos,
    subsetSum_actualWindow_upper p t T (columnCount p T+1) hp ht
      (columnCount_dyadic_upper p t T hp ht) n hsub,
    subsetSum_shortRepresentation p t hp ho n hpos hsub, hb⟩

/-- The energy inequality is discharged from the concrete window term bound and
the sole scale condition columnCount(pT)+1 ≤ q². -/
theorem criticalValues_energy (p t T q : Nat) (hp : 1 < p)
    (ht : t ≤ 2*T) (hq : columnCount p T+1 ≤ q*q) :
    4*energy (actualWeights p t 0 (columnCount p t)) ≤
      ((4*p*T*q : Nat) : Int)*((4*p*T*q : Nat) : Int) := by
  have hc : columnCount p t ≤ q*q :=
    Nat.le_trans (columnCount_dyadic_upper p t T hp ht) hq
  have hci : (columnCount p t : Int) ≤ (q : Int)*(q : Int) := by
    have hh : (columnCount p t : Int) ≤ ((q*q : Nat) : Int) := by omega
    simpa only [Int.natCast_mul] using hh
  have he := energy_le_uniform (actualWeights p t 0 (columnCount p t))
    ((2*p*T : Nat) : Int) (full_actualWeights_dyadic_bound p t T hp ht)
  rw [actualWeights_length] at he
  have hB : (0 : Int) ≤ ((2*p*T : Nat) : Int) := Int.natCast_nonneg _
  have hBB : (0 : Int) ≤ ((2*p*T : Nat) : Int)*((2*p*T : Nat) : Int) :=
    Int.mul_nonneg hB hB
  have hm := Int.mul_le_mul_of_nonneg_right hci hBB
  have he' : energy (actualWeights p t 0 (columnCount p t)) ≤
      (q : Int)*(q : Int)*((2*p*T : Nat) : Int)*((2*p*T : Nat) : Int) := by
    have hfirst : energy (actualWeights p t 0 (columnCount p t)) ≤
        (columnCount p t : Int)*
          (((2*p*T : Nat) : Int)*((2*p*T : Nat) : Int)) := by
      simpa only [Int.mul_assoc] using he
    have hfinal := Int.le_trans hfirst hm
    simpa only [Int.mul_assoc] using hfinal
  have hscaled := Int.mul_le_mul_of_nonneg_left he' (by decide : (0 : Int) ≤ 4)
  have hpoly : 4*((q : Int)*(q : Int)*
      ((2*p*T : Nat) : Int)*((2*p*T : Nat) : Int)) =
      ((4*p*T*q : Nat) : Int)*((4*p*T*q : Nat) : Int) := by
    simp only [Int.natCast_mul]
    grind
  rw [hpoly] at hscaled
  exact hscaled

/-- At every actual window in [T,2T], at least half of 2^columnCount(pT)
different subset sums survive as positive concentrated integers. -/
theorem criticalValues_count (p t T q : Nat) (hp : 1 < p)
    (ho : p % 2 = 1) (hT : 0 < T) (htl : T ≤ t) (htu : t ≤ 2*T)
    (hq : 1 ≤ q) (hscale : columnCount p T+1 ≤ q*q) :
    2^(columnCount p T) ≤ 2*(criticalValues p t T q).length := by
  have ht : 0 < t := by omega
  have hRnat : 0 < 4*p*T*q :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hT) (by omega)
  have hR : (0 : Int) < ((4*p*T*q : Nat) : Int) := by omega
  have hRsq : (0 : Int) <
      ((4*p*T*q : Nat) : Int)*((4*p*T*q : Nat) : Int) :=
    Int.mul_pos hR hR
  have hlen : 2 ≤ (actualWeights p t 0 (columnCount p t)).length := by
    simpa only [actualWeights_length] using columnCount_ge_two p t hp ho ht
  have hh := positive_concentrated_half (actualWeights p t 0 (columnCount p t))
    (((4*p*T*q : Nat) : Int)*((4*p*T*q : Nat) : Int))
    (full_actualWeights_positive p t hp ht) hlen hRsq
    (criticalValues_energy p t T q hp htu hscale)
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2)
    (columnCount_mono p T t htl)
  calc
    2^(columnCount p T) ≤ 2^(columnCount p t) := hm
    _ ≤ 2*(criticalValues p t T q).length := by
      simpa only [criticalValues, actualWeights_length] using hh

theorem criticalValues_fixture :
    criticalValues 3 5 5 3 =
      [8,12,20,6,14,18,26,9,17,21,29,15,23,27,35] := by decide

#print axioms criticalValues_nodup
#print axioms criticalValues_mem
#print axioms criticalValues_energy
#print axioms criticalValues_count
#print axioms criticalValues_fixture

end Erdos845Critical

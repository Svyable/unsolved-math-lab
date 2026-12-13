import Std

namespace Erdos461

/-- A common divisor at least as large as the window length cannot divide two
distinct entries of that window. This is a core candidate, not the normal-order theorem. -/
theorem large_common_divisor_forces_equal
    (n t i j d : Nat) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ t)
    (htd : t ≤ d) (hdi : d ∣ n + i) (hdj : d ∣ n + j) : i = j := by
  have heq : (n + i) + (j - i) = n + j := by omega
  have hdiff : d ∣ j - i := (Nat.dvd_add_iff_right hdi).2 (by rw [heq]; exact hdj)
  by_cases h : i = j
  · exact h
  · have hp : 0 < j - i := by omega
    have hle := Nat.le_of_dvd hp hdiff
    omega

example : (4 : Nat) ∣ 4 ∧ (4 : Nat) ∣ 8 ∧ 4 ≠ 8 := by decide

#print axioms large_common_divisor_forces_equal

end Erdos461

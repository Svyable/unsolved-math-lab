import QuasiSidonCore
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.GCD.Basic

/-!
# Explicit factorial steps for the quasi-Sidon block mechanism

The block steps need not be primes. Factorial multiples construct arbitrarily many
pairwise coprime steps in the required factor-two interval. This removes the prime
supply premise from the finite mechanism. Compactness still requires Sidon
addresses of quadratic diameter, and no literature novelty is asserted.
-/
namespace NovelVariants.QuasiSidon

/-- Length of each progression in the elementary factorial-step family. -/
def factorialLength (t : ℕ) : ℕ := t.factorial * t + 1

/-- All step sizes are congruent to one modulo t!, within [k,2k]. -/
def factorialSteps {t : ℕ} (i : Fin t) : ℕ :=
  t.factorial * (t + i.val) + 1

theorem factorialLength_pos (t : ℕ) : 0 < factorialLength t := by
  unfold factorialLength
  omega

theorem factorialSteps_lower {t : ℕ} (i : Fin t) :
    factorialLength t ≤ factorialSteps i := by
  simp only [factorialLength, factorialSteps, Nat.mul_add]
  omega

theorem factorialSteps_upper {t : ℕ} (i : Fin t) :
    factorialSteps i ≤ 2 * factorialLength t := by
  have hm := Nat.mul_le_mul_left t.factorial (Nat.le_of_lt i.isLt)
  simp only [factorialLength, factorialSteps, Nat.mul_add]
  omega

/-- Factorial divisibility kills every possible common divisor of two steps. -/
theorem factorialSteps_coprime_of_lt {t : ℕ} (i j : Fin t) (hij : i < j) :
    Nat.Coprime (factorialSteps i) (factorialSteps j) := by
  let M := t.factorial
  let d := Nat.gcd (factorialSteps i) (factorialSteps j)
  have hd_left : d ∣ factorialSteps i := Nat.gcd_dvd_left _ _
  have hd_right : d ∣ factorialSteps j := Nat.gcd_dvd_right _ _
  have hiM : Nat.Coprime (factorialSteps i) M := by
    simp [factorialSteps, M]
  have hdM : Nat.Coprime d M := hiM.of_dvd_left hd_left
  have hdiff :
      factorialSteps i + M * (j.val - i.val) = factorialSteps j := by
    have hm := Nat.mul_le_mul_left t.factorial (show i.val ≤ j.val from le_of_lt hij)
    simp only [factorialSteps, M, Nat.mul_add, Nat.mul_sub_left_distrib]
    omega
  have hdprod : d ∣ M * (j.val - i.val) := by
    apply (Nat.dvd_add_iff_right hd_left).mpr
    rw [hdiff]
    exact hd_right
  have hddiff : d ∣ j.val - i.val := hdM.dvd_of_dvd_mul_left hdprod
  have hdiffM : j.val - i.val ∣ M := by
    exact Nat.dvd_factorial (Nat.sub_pos_of_lt hij)
      (by omega : j.val - i.val ≤ t)
  show d = 1
  exact hdM.eq_one_of_dvd (hddiff.trans hdiffM)

theorem factorialSteps_coprime {t : ℕ} (i j : Fin t) (hij : i ≠ j) :
    Nat.Coprime (factorialSteps i) (factorialSteps j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact factorialSteps_coprime_of_lt i j h
  · exact (factorialSteps_coprime_of_lt j i h).symm

/-- Every Sidon address list now gives counted block data without prime hypotheses. -/
theorem factorial_blockSet_count {t : ℕ} (b : Fin t → ℕ) (haddr : SidonAddresses b) :
    (blockSet (factorialLength t) b factorialSteps).card = t * factorialLength t ∧
    t.choose 2 * factorialLength t ^ 2 ≤
      (sumset (blockSet (factorialLength t) b factorialSteps)).card := by
  exact blockSet_sumset_lower_bound b factorialSteps (factorialLength_pos t) haddr
    factorialSteps_lower factorialSteps_upper factorialSteps_coprime

theorem factorial_ge_two_mul {t : ℕ} (ht : 3 ≤ t) :
    2 * t ≤ t.factorial := by
  have htwo : 2 ≤ (t - 1).factorial := by
    have h := Nat.factorial_le (by omega : 2 ≤ t - 1)
    simpa using h
  have hmul := Nat.mul_le_mul_left t htwo
  rw [Nat.mul_factorial_pred (by omega : t ≠ 0)] at hmul
  simpa only [Nat.mul_comm] using hmul

/-- The factorial itself is a valid local Sidon-core cap. -/
theorem factorial_core_cap {t : ℕ} (ht : 3 ≤ t) :
    factorialLength t - 1 < (t.factorial + 1).choose 2 := by
  have htwo := factorial_ge_two_mul ht
  have hprod := Nat.mul_le_mul_right t.factorial htwo
  have hchoose := Nat.choose_succ_right_eq (t.factorial + 1) 1
  simp only [Nat.choose_one_right, Nat.add_sub_cancel] at hchoose
  unfold factorialLength
  simp only [Nat.add_sub_cancel]
  nlinarith [Nat.factorial_pos t]

/-- Exact vanishing-core certificate: every Sidon core is smaller than a 1/t
fraction of the constructed set, for t at least three. -/
theorem factorial_core_strict_ratio {t : ℕ} (b : Fin t → ℕ)
    (ht : 3 ≤ t) (haddr : SidonAddresses b)
    (S : Finset ℕ) (hS : S ⊆ blockSet (factorialLength t) b factorialSteps)
    (hSidon : SidonOn S) :
    t * S.card < (blockSet (factorialLength t) b factorialSteps).card := by
  have hc : S.card ≤ t * t.factorial :=
    sidon_subset_blockSet_card_le (r := t.factorial) b factorialSteps
      (factorialLength_pos t)
      (fun i => lt_of_lt_of_le (factorialLength_pos t) (factorialSteps_lower i))
      (factorial_core_cap ht) S hS hSidon
  have hlen : t * t.factorial < factorialLength t := by
    unfold factorialLength
    nlinarith
  have hslt := lt_of_le_of_lt hc hlen
  rw [(factorial_blockSet_count b haddr).1]
  exact Nat.mul_lt_mul_of_pos_left hslt (by omega)

/-- Both finite mechanisms in one theorem with only the Sidon-address input. -/
theorem factorial_blockSet_mechanism {t : ℕ} (b : Fin t → ℕ)
    (ht : 3 ≤ t) (haddr : SidonAddresses b) :
    (blockSet (factorialLength t) b factorialSteps).card = t * factorialLength t ∧
    t.choose 2 * factorialLength t ^ 2 ≤
      (sumset (blockSet (factorialLength t) b factorialSteps)).card ∧
    ∀ S : Finset ℕ, S ⊆ blockSet (factorialLength t) b factorialSteps →
      SidonOn S →
      t * S.card < (blockSet (factorialLength t) b factorialSteps).card := by
  exact ⟨(factorial_blockSet_count b haddr).1,
    (factorial_blockSet_count b haddr).2,
    factorial_core_strict_ratio b ht haddr⟩

#print axioms factorialSteps_coprime
#print axioms factorial_blockSet_count
#print axioms factorial_core_cap
#print axioms factorial_core_strict_ratio
#print axioms factorial_blockSet_mechanism

end NovelVariants.QuasiSidon

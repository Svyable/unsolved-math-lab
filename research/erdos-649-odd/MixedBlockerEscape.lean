/-
A finite-blocker escape theorem for Tong's reverse question at q=3.
This is a method obstruction, not a proof that the full reverse question is false.
-/
import FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos649Mixed

/-- A factorial exponent simultaneously annihilates every small prime's
base-three multiplicative residue, except the prime three itself. -/
theorem factorial_residue_three (r H : ℕ) (hr : r.Prime)
    (hr3 : 3 < r) (hrH : r ≤ H) :
    (3 : ZMod r) ^ H.factorial = 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hnz : (3 : ZMod r) ≠ 0 := by
    intro he
    have hd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa only [Nat.cast_ofNat] using he)
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  have hf := ZMod.pow_card_sub_one_eq_one hnz
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < r - 1) (by omega : r - 1 ≤ H)
  rw [hk, pow_mul, hf, one_pow]

/-- On the fixed finite prime window, inserting a positive power of three
leaves the divisibility pattern of the two-power predecessor unchanged. -/
theorem finite_window_dvd_iff (a H r : ℕ) (hr : r.Prime)
    (hr3 : 3 < r) (hrH : r ≤ H) :
    r ∣ 2 ^ a * 3 ^ H.factorial - 1 ↔ r ∣ 2 ^ a - 1 := by
  have hf := factorial_residue_three r H hr hr3 hrH
  have hA : 1 ≤ (2 : ℕ) ^ a := by
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hB : 1 ≤ (2 : ℕ) ^ a * 3 ^ H.factorial := by
    exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
  calc
    r ∣ 2 ^ a * 3 ^ H.factorial - 1 ↔
        ((2 ^ a * 3 ^ H.factorial - 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).symm
    _ ↔ ((2 ^ a - 1 : ℕ) : ZMod r) = 0 := by
      simp only [Nat.cast_sub hA, Nat.cast_sub hB, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one, hf, mul_one]
    _ ↔ r ∣ 2 ^ a - 1 := ZMod.natCast_eq_zero_iff _ _

/-- A finite list of larger prime blockers cannot certify exclusion of p
when p already occurs on the pure base-two axis. The witness here is an
actual mixed successor with largest prime factor three. -/
theorem finite_blocker_escape (p a H : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (ha : 0 < a) (hpa : (2 ^ a - 1).maxPrimeFac = p) (hpH : p ≤ H) :
    ∃ b : ℕ, 0 < b ∧ (2 ^ a * 3 ^ b).maxPrimeFac = 3 ∧
      p ∣ 2 ^ a * 3 ^ b - 1 ∧
      ∀ r : ℕ, r.Prime → p < r → r ≤ H → ¬ r ∣ 2 ^ a * 3 ^ b - 1 := by
  let b := H.factorial
  have hb : 0 < b := Nat.factorial_pos _
  have hmax : (2 ^ a * 3 ^ b).maxPrimeFac = 3 := by
    rw [Nat.maxPrimeFac_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)),
      Nat.maxPrimeFac_pow ha.ne' 2, Nat.maxPrimeFac_pow hb.ne' 3,
      (by decide : Nat.Prime 2).maxPrimeFac_eq_self,
      (by decide : Nat.Prime 3).maxPrimeFac_eq_self]
    decide
  have hpdiv : p ∣ 2 ^ a - 1 := hpa ▸ Nat.maxPrimeFac_dvd
  have hpnew := (finite_window_dvd_iff a H p hp hp3 hpH).mpr hpdiv
  have htwo : 2 ≤ (2 : ℕ) ^ a := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ a)
    simpa only [pow_one] using h
  refine ⟨b, hb, hmax, hpnew, ?_⟩
  intro r hr hpr hrH hdiv
  have hrdiv := (finite_window_dvd_iff a H r hr (by omega) hrH).mp hdiv
  have hle := Nat.le_maxPrimeFac (by omega : 2 ^ a - 1 ≠ 0) hr hrdiv
  rw [hpa] at hle
  omega

/-- Infinitely many p lie on the pure base-two axis: every large prime
divides a suitable Fermat predecessor. -/
theorem infinite_axis_primes :
    {p : ℕ | p.Prime ∧ 3 < p ∧ ∃ a : ℕ, 0 < a ∧ (2 ^ a - 1).maxPrimeFac = p}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro C
  obtain ⟨r, hrC, hr⟩ := Nat.exists_infinite_primes (max (C + 1) 5)
  have hr5 : 5 ≤ r := (le_max_right _ _).trans hrC
  have hrgt : C < r := by have := (le_max_left (C + 1) 5).trans hrC; omega
  let _ : Fact r.Prime := ⟨hr⟩
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro he
    have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa only [Nat.cast_ofNat] using he)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have ha : 0 < r - 1 := by omega
  have hfour : 4 ≤ (2 : ℕ) ^ (r - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ r - 1)
  have hle : 1 ≤ (2 : ℕ) ^ (r - 1) := by omega
  have hd : r ∣ 2 ^ (r - 1) - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      ZMod.pow_card_sub_one_eq_one h2, sub_self]
  let p := (2 ^ (r - 1) - 1).maxPrimeFac
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt _ (by omega)
  have hrp : r ≤ p := Nat.le_maxPrimeFac (by omega) hr hd
  exact ⟨p, ⟨hp, by omega, r - 1, ha, rfl⟩, by omega⟩

/-- The obstruction to finite fixed blocker covers itself occurs for
infinitely many target primes. -/
theorem infinitely_many_escape_targets :
    {p : ℕ | p.Prime ∧ 3 < p ∧
      ∀ H : ℕ, p ≤ H → ∃ n : ℕ, (n + 1).maxPrimeFac = 3 ∧ p ∣ n ∧
        ∀ r : ℕ, r.Prime → p < r → r ≤ H → ¬ r ∣ n}.Infinite := by
  apply infinite_axis_primes.mono
  intro p hp
  obtain ⟨ha, ha0, hap⟩ := hp.2.2
  refine ⟨hp.1, hp.2.1, ?_⟩
  intro H hpH
  obtain ⟨b, _, hm, hdiv, havoid⟩ :=
    finite_blocker_escape p ha H hp.1 hp.2.1 ha0 hap hpH
  have hpos : 0 < (2 : ℕ) ^ ha * 3 ^ b :=
    Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
  refine ⟨2 ^ ha * 3 ^ b - 1, ?_, hdiv, havoid⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ ha * 3 ^ b)]

/-- An explicit escape target that is itself excluded on the pure-three
axis. The prime 31 is the greatest prime factor of 2^5-1. -/
theorem escape_31 (H : ℕ) (hH : 31 ≤ H) :
    ∃ b : ℕ, 0 < b ∧ (2 ^ 5 * 3 ^ b).maxPrimeFac = 3 ∧
      31 ∣ 2 ^ 5 * 3 ^ b - 1 ∧
      ∀ r : ℕ, r.Prime → 31 < r → r ≤ H → ¬ r ∣ 2 ^ 5 * 3 ^ b - 1 :=
  finite_blocker_escape 31 5 H (by decide) (by decide) (by decide) (by decide +kernel) hH

/-- Base-three order 30 at 31. -/
theorem order31 : orderOf (3 : ZMod 31) = 30 := by
  have hd := orderOf_dvd_of_pow_eq_one (by decide : (3 : ZMod 31) ^ 30 = 1)
  have ht : ∀ d ≤ 30, d ∣ 30 → (3 : ZMod 31) ^ d = 1 → d = 30 := by decide +kernel
  exact ht _ (Nat.le_of_dvd (by decide) hd) hd (pow_orderOf_eq_one _)

theorem pure_three_excludes_31 (b : ℕ) (hb : 0 < b) :
    (3 ^ b - 1).maxPrimeFac ≠ 31 := by
  intro he
  have hdiv : 31 ∣ 3 ^ b - 1 := he ▸ Nat.maxPrimeFac_dvd
  have hthree : 3 ≤ (3 : ℕ) ^ b := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ b)
    simpa only [pow_one] using h
  have hle : 1 ≤ (3 : ℕ) ^ b := by omega
  have hz := (ZMod.natCast_eq_zero_iff (3 ^ b - 1) 31).mpr hdiv
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hz
  have hd := orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp hz)
  rw [order31] at hd
  obtain ⟨k, hk⟩ := hd
  have hrpow : (3 : ZMod 271) ^ b = 1 := by
    rw [hk, pow_mul, show (3 : ZMod 271) ^ 30 = 1 by decide, one_pow]
  have h271 : 271 ∣ 3 ^ b - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hrpow, sub_self]
  have hmax := Nat.le_maxPrimeFac (by omega : 3 ^ b - 1 ≠ 0)
    (by decide : Nat.Prime 271) h271
  rw [he] at hmax
  omega

#print axioms factorial_residue_three
#print axioms finite_window_dvd_iff
#print axioms finite_blocker_escape
#print axioms infinite_axis_primes
#print axioms infinitely_many_escape_targets
#print axioms escape_31
#print axioms order31
#print axioms pure_three_excludes_31
end Erdos649Mixed

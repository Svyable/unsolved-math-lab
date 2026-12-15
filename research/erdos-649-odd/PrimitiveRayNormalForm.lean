/-
Exact primitive-ray reduction of the q=3 branch of Tong's reverse question.
The normal form retains the actual greatest prime divisor, not merely
divisibility by the target prime.
-/
import FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LSeries.PrimesInAP

set_option autoImplicit false
set_option warningAsError true

namespace Erdos649Rays

def base (a b : ℕ) : ℕ := 2 ^ a * 3 ^ b

theorem base_ge_three (a b : ℕ) (hb : 0 < b) : 3 ≤ base a b := by
  have ha : 1 ≤ (2 : ℕ) ^ a := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have h := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ b)
  rw [pow_one] at h
  unfold base
  calc
    3 ≤ 3 ^ b := h
    _ = 1 * 3 ^ b := by rw [one_mul]
    _ ≤ 2 ^ a * 3 ^ b := Nat.mul_le_mul_right _ ha

theorem base_pow (a b d : ℕ) : base a b ^ d = base (a * d) (b * d) := by
  simp only [base, mul_pow, pow_mul]

theorem max_two_pow_le (a : ℕ) : (2 ^ a : ℕ).maxPrimeFac ≤ 2 := by
  by_cases h : a = 0
  · subst a
    simp
  · rw [Nat.maxPrimeFac_pow h, (by decide : Nat.Prime 2).maxPrimeFac_eq_self]

theorem base_max_three (a b : ℕ) (hb : 0 < b) : (base a b).maxPrimeFac = 3 := by
  unfold base
  rw [Nat.maxPrimeFac_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)),
    Nat.maxPrimeFac_pow hb.ne', (by decide : Nat.Prime 3).maxPrimeFac_eq_self]
  exact max_eq_right ((max_two_pow_le a).trans (by decide))

/-- Every positive three-smooth integer is an actual mixed power. -/
theorem smooth_three_factor (n : ℕ) :
    n ≠ 0 → n.maxPrimeFac ≤ 3 → ∃ a b : ℕ, n = base a b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hN
    by_cases h1 : n = 1
    · exact ⟨0, 0, by simpa [base] using h1⟩
    let p := n.maxPrimeFac
    have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt n (by omega)
    have hpP : p ≤ 3 := hN
    have hp2 := hp.two_le
    obtain ⟨k, hnk⟩ := (show p ∣ n from Nat.maxPrimeFac_dvd)
    have hk : k ≠ 0 := by
      intro hz
      apply hn
      rw [hnk, hz, Nat.mul_zero]
    have hkn : k < n := by
      have hx := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hk)
      rw [Nat.one_mul, ← hnk] at hx
      exact hx
    have hkP : k.maxPrimeFac ≤ 3 := by
      rw [hnk, Nat.maxPrimeFac_mul hp.ne_zero hk] at hN
      exact (le_max_right _ _).trans hN
    obtain ⟨a, b, hab⟩ := ih k hkn hk hkP
    have he : p = 2 ∨ p = 3 := by omega
    rcases he with h2 | h3
    · refine ⟨a + 1, b, ?_⟩
      rw [hnk, h2, hab]
      simp only [base, pow_succ]
      ac_rfl
    · refine ⟨a, b + 1, ?_⟩
      rw [hnk, h3, hab]
      simp only [base, pow_succ]
      ac_rfl

theorem exact_three_factor (n : ℕ) :
    n.maxPrimeFac = 3 ↔ ∃ a b : ℕ, 0 < b ∧ n = base a b := by
  constructor
  · intro hn
    have hn0 : n ≠ 0 := by
      intro h
      subst n
      simp at hn
    obtain ⟨a, b, hab⟩ := smooth_three_factor n hn0 hn.le
    have hb : b ≠ 0 := by
      intro hz
      subst b
      have he : n = 2 ^ a := by simpa [base] using hab
      rw [he] at hn
      have := max_two_pow_le a
      omega
    exact ⟨a, b, Nat.pos_of_ne_zero hb, hab⟩
  · rintro ⟨a, b, hb, rfl⟩
    exact base_max_three a b hb

theorem predecessor_dvd_iff_order (p x d : ℕ) (hx : 1 ≤ x) :
    p ∣ x ^ d - 1 ↔ orderOf (x : ZMod p) ∣ d := by
  have hxpow : 1 ≤ x ^ d := one_le_pow₀ hx
  calc
    p ∣ x ^ d - 1 ↔ ((x ^ d - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).symm
    _ ↔ (x : ZMod p) ^ d = 1 := by
      rw [Nat.cast_sub hxpow, Nat.cast_pow, Nat.cast_one, sub_eq_zero]
    _ ↔ orderOf (x : ZMod p) ∣ d := orderOf_dvd_iff_pow_eq_one.symm

/-- A divisor retaining p cannot have a smaller largest prime factor
when the original integer has largest prime factor p. -/
theorem retain_max_of_dvd (p m n : ℕ) (hp : p.Prime)
    (hm : 1 < m) (hn : n ≠ 0) (hdiv : m ∣ n) (hpm : p ∣ m)
    (hmax : n.maxPrimeFac = p) : m.maxPrimeFac = p := by
  apply le_antisymm
  · have hq := Nat.prime_maxPrimeFac_of_one_lt m hm
    have hle := Nat.le_maxPrimeFac hn hq (dvd_trans Nat.maxPrimeFac_dvd hdiv)
    simpa only [hmax] using hle
  · exact Nat.le_maxPrimeFac (by omega) hp hpm

/-- Exact least-exponent certificate along a ray. -/
theorem ray_minimal (p x d : ℕ) (hp : p.Prime) (hx : 2 ≤ x)
    (hd : 0 < d) (hmax : (x ^ d - 1).maxPrimeFac = p) :
    let e := orderOf (x : ZMod p)
    0 < e ∧ e ∣ d ∧ e ∣ p - 1 ∧ (x ^ e - 1).maxPrimeFac = p := by
  dsimp
  let e := orderOf (x : ZMod p)
  have hpd : p ∣ x ^ d - 1 := hmax ▸ Nat.maxPrimeFac_dvd
  have hed : e ∣ d := (predecessor_dvd_iff_order p x d (by omega)).mp hpd
  have he : 0 < e := Nat.pos_of_dvd_of_pos hed hd
  have hpmin : p ∣ x ^ e - 1 :=
    (predecessor_dvd_iff_order p x e (by omega)).mpr (dvd_refl e)
  let _ : Fact p.Prime := ⟨hp⟩
  have hxne : (x : ZMod p) ≠ 0 := by
    intro hz
    have hpow : (x : ZMod p) ^ d = 1 := orderOf_dvd_iff_pow_eq_one.mp hed
    rw [hz, zero_pow hd.ne'] at hpow
    exact zero_ne_one hpow
  have hep : e ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hxne
  have hxd : x ^ e - 1 ∣ x ^ d - 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.pow_sub_one_mod_pow_sub_one, Nat.mod_eq_zero_of_dvd hed, pow_zero, Nat.sub_self]
  have hxe : x ≤ x ^ e := by
    have h := Nat.pow_le_pow_right (by omega : 0 < x) (by omega : 1 ≤ e)
    simpa only [pow_one] using h
  have hxdd : x ≤ x ^ d := by
    have h := Nat.pow_le_pow_right (by omega : 0 < x) (by omega : 1 ≤ d)
    simpa only [pow_one] using h
  have hm0 : x ^ e - 1 ≠ 0 := by omega
  have hp_le := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpmin
  have hmgt : 1 < x ^ e - 1 := lt_of_lt_of_le hp.one_lt hp_le
  have hn0 : x ^ d - 1 ≠ 0 := by omega
  exact ⟨he, hed, hep, retain_max_of_dvd p (x ^ e - 1) (x ^ d - 1) hp hmgt hn0 hxd hpmin hmax⟩

/-- Every actual q=3 realization reduces to a primitive direction,
at exactly its first return to 1 modulo p. The converse is immediate. -/
theorem realization_iff_primitive_ray (p : ℕ) (hp : p.Prime) :
    (∃ n : ℕ, n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = 3) ↔
    ∃ u v : ℕ, 0 < v ∧ Nat.Coprime u v ∧
      let e := orderOf (base u v : ZMod p)
      0 < e ∧ e ∣ p - 1 ∧ (base u v ^ e - 1).maxPrimeFac = p := by
  constructor
  · rintro ⟨n, hn, hs⟩
    obtain ⟨a, b, hb, hab⟩ := (exact_three_factor (n + 1)).mp hs
    let d := a.gcd b
    let u := a / d
    let v := b / d
    have hd : 0 < d := Nat.gcd_pos_of_pos_right a hb
    have hv : 0 < v := Nat.div_gcd_pos_of_pos_right a hb
    have hc : Nat.Coprime u v := Nat.gcd_div_gcd_div_gcd_of_pos_right hb
    have haeq : u * d = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
    have hbeq : v * d = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
    have heq : base u v ^ d = n + 1 := by
      rw [base_pow, haeq, hbeq, ← hab]
    have hmax : (base u v ^ d - 1).maxPrimeFac = p := by
      have hsub : base u v ^ d - 1 = n := by omega
      rw [hsub, hn]
    have h := ray_minimal p (base u v) d hp ((by decide : 2 ≤ 3).trans (base_ge_three u v hv)) hd hmax
    exact ⟨u, v, hv, hc, h.1, h.2.2.1, h.2.2.2⟩
  · rintro ⟨u, v, hv, _, he, _, hm⟩
    let e := orderOf (base u v : ZMod p)
    have hbase : 1 ≤ base u v ^ e := one_le_pow₀ ((by decide : 1 ≤ 3).trans (base_ge_three u v hv))
    refine ⟨base u v ^ e - 1, hm, ?_⟩
    rw [Nat.sub_add_cancel hbase, base_pow]
    exact base_max_three _ _ (Nat.mul_pos hv he)

/-- For primes 7 mod 24, the complete odd-b branch is impossible
even at the divisibility level. -/
theorem odd_three_exponent_excluded (p a b : ℕ) (hclass : p % 24 = 7)
    (hb : Odd b) : ¬ p ∣ base a b - 1 := by
  have h8 : p % 8 = 7 := by omega
  have h4 : p % 4 = 3 := by omega
  have h3 : p % 3 = 1 := by omega
  have h2 : p % 2 = 1 := by omega
  have hodd : Odd p := Nat.odd_iff.mpr h2
  have hJ2 : jacobiSym (2 : ℤ) p = 1 := by
    rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight, h2, h8]
    decide
  have hJp : jacobiSym (p : ℤ) 3 = 1 := by
    rw [jacobiSym.mod_left (p : ℤ) 3]
    have hc : (p : ℤ) % 3 = 1 := by omega
    change jacobiSym ((p : ℤ) % 3) 3 = 1
    rw [hc, jacobiSym.one_left]
  have hJ3 : jacobiSym (3 : ℤ) p = -1 := by
    have h := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (by decide) h4
    simpa only [Nat.cast_ofNat, hJp] using h
  intro hd
  have hbp : 0 < b := by obtain ⟨k, hk⟩ := hb; omega
  have hle : 1 ≤ base a b := (by decide : 1 ≤ 3).trans (base_ge_three a b hbp)
  have hdiv : (p : ℤ) ∣ ((base a b : ℕ) : ℤ) - 1 := by
    have hh := Int.natCast_dvd_natCast.mpr hd
    rwa [Nat.cast_sub hle, Nat.cast_one] at hh
  have hmod : (base a b : ℤ) ≡ 1 [ZMOD p] :=
    (Int.modEq_iff_dvd.mpr hdiv).symm
  have hJ : jacobiSym (base a b : ℤ) p = 1 :=
    (jacobiSym.mod_left' hmod).trans (jacobiSym.one_left p)
  simp only [base, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left,
    jacobiSym.pow_left, hJ2, hJ3, one_pow, one_mul, hb.neg_one_pow] at hJ
  omega

theorem infinite_odd_exponent_missing :
    {p : ℕ | p.Prime ∧ ∀ a b : ℕ, Odd b → ¬ p ∣ base a b - 1}.Infinite := by
  have hinf := Nat.infinite_setOfPred_prime_and_eq_mod
    (q := 24) (a := (7 : ZMod 24))
    ((ZMod.isUnit_iff_coprime 7 24).mpr (by decide))
  apply hinf.mono
  intro p hp
  have hcast : (p : ZMod 24) = ((7 : ℕ) : ZMod 24) := by simpa only [Nat.cast_ofNat] using hp.2
  have hm : p % 24 = 7 := by
    simpa using (ZMod.natCast_eq_natCast_iff' _ _ 24).mp hcast
  exact ⟨hp.1, fun a b hb => odd_three_exponent_excluded p a b hm hb⟩

/-- The even-exponent sector survives: 35+1=2²3², P(35)=7. -/
theorem even_sector_control :
    (base 2 2 - 1).maxPrimeFac = 7 ∧ (base 2 2).maxPrimeFac = 3 := by decide +kernel

#print axioms base_ge_three
#print axioms base_pow
#print axioms max_two_pow_le
#print axioms base_max_three
#print axioms smooth_three_factor
#print axioms exact_three_factor
#print axioms predecessor_dvd_iff_order
#print axioms retain_max_of_dvd
#print axioms ray_minimal
#print axioms realization_iff_primitive_ray
#print axioms odd_three_exponent_excluded
#print axioms infinite_odd_exponent_missing
#print axioms even_sector_control
end Erdos649Rays

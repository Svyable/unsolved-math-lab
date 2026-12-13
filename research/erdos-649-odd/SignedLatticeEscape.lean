/-
Signed exponent escape for the reverse q=3 problem.
The signed difference 3^v - 2^u need not itself be a consecutive smooth pair.
Fermat lifts its entire finite prime-divisibility pattern to a positive
mixed-power endpoint. All theorems refer to the canonical maxPrimeFac.
-/
import FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Erdos649Signed

def liftExp (u H : ℕ) := u * (H.factorial - 1)

theorem factorial_two (r H : ℕ) (hr : r.Prime) (hr3 : 3 < r)
    (hrH : r ≤ H) : (2 : ZMod r) ^ H.factorial = 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hz : (2 : ZMod r) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 r).mp (by
      simpa only [Nat.cast_ofNat] using he)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hf := ZMod.pow_card_sub_one_eq_one hz
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < r - 1)
    (by omega : r - 1 ≤ H)
  rw [hk, pow_mul, hf, one_pow]

theorem lift_exp_positive (u H : ℕ) (hu : 0 < u) (hH : 3 < H) :
    0 < liftExp u H := by
  have hdiv : 2 ∣ H.factorial :=
    Nat.dvd_factorial (by decide) (by omega)
  have hfac := Nat.le_of_dvd (Nat.factorial_pos H) hdiv
  exact Nat.mul_pos hu (by omega : 0 < H.factorial - 1)

/-- Exact finite-window transfer from a signed difference. -/
theorem signed_window_iff (u v H r : ℕ) (hr : r.Prime)
    (hr3 : 3 < r) (hrH : r ≤ H) (hgap : 2 ^ u ≤ 3 ^ v) :
    r ∣ 2 ^ liftExp u H * 3 ^ v - 1 ↔ r ∣ 3 ^ v - 2 ^ u := by
  have hf := factorial_two r H hr hr3 hrH
  have hsum : u + liftExp u H = u * H.factorial := by
    unfold liftExp
    calc
      u + u * (H.factorial - 1) = u * 1 + u * (H.factorial - 1) := by rw [mul_one]
      _ = u * (1 + (H.factorial - 1)) := by rw [Nat.mul_add]
      _ = u * H.factorial := by
        rw [Nat.add_comm 1, Nat.sub_add_cancel (Nat.factorial_pos H)]
  have hmul : (2 : ZMod r)^u * (2 : ZMod r)^liftExp u H = 1 := by
    rw [← pow_add, hsum, mul_comm u H.factorial, pow_mul, hf, one_pow]
  have hA : 1 ≤ (2 : ℕ) ^ liftExp u H * 3 ^ v :=
    Nat.one_le_iff_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hA, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero,
    ← ZMod.natCast_eq_zero_iff, Nat.cast_sub hgap, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_ofNat, sub_eq_zero]
  constructor
  · intro he
    calc
      (3 : ZMod r)^v = ((2 : ZMod r)^u * (2 : ZMod r)^liftExp u H) * (3 : ZMod r)^v := by rw [hmul, one_mul]
      _ = (2 : ZMod r)^u := by rw [mul_assoc, he, mul_one]
  · intro he
    rw [he, mul_comm]
    exact hmul

theorem mixed_max_three (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (2^a * 3^b : ℕ).maxPrimeFac = 3 := by
  rw [Nat.maxPrimeFac_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)),
    Nat.maxPrimeFac_pow ha.ne' 2, Nat.maxPrimeFac_pow hb.ne' 3,
    (by decide : Nat.Prime 2).maxPrimeFac_eq_self,
    (by decide : Nat.Prime 3).maxPrimeFac_eq_self]
  decide

/-- Any signed positive gap with maximum prime p supplies a full mixed
endpoint escaping every finite prime window above p. -/
theorem signed_escape (p u v H : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (hu : 0 < u) (hv : 0 < v) (hgap : 2^u < 3^v)
    (hmax : (3^v - 2^u : ℕ).maxPrimeFac = p) (hpH : p ≤ H) :
    ∃ a : ℕ, 0 < a ∧ (2^a * 3^v : ℕ).maxPrimeFac = 3 ∧
      p ∣ 2^a * 3^v - 1 ∧
      ∀ r : ℕ, r.Prime → p < r → r ≤ H → ¬ r ∣ 2^a * 3^v - 1 := by
  let a := liftExp u H
  have ha : 0 < a := lift_exp_positive u H hu (by omega)
  have hpdiv : p ∣ 3^v - 2^u := hmax ▸ Nat.maxPrimeFac_dvd
  have hpnew := (signed_window_iff u v H p hp hp3 hpH hgap.le).mpr hpdiv
  refine ⟨a, ha, mixed_max_three a v ha hv, hpnew, ?_⟩
  intro r hr hpr hrH hd
  have hrd := (signed_window_iff u v H r hr (by omega) hrH hgap.le).mp hd
  have hle := Nat.le_maxPrimeFac (by omega : 3^v - 2^u ≠ 0) hr hrd
  rw [hmax] at hle
  omega

/-- There are arbitrarily large primes realized as largest prime factors
of strictly signed gaps, even with the two exponents equal. -/
theorem infinite_signed_axis :
    {p : ℕ | p.Prime ∧ 3 < p ∧ ∃ e : ℕ, 0 < e ∧
      (3^e - 2^e : ℕ).maxPrimeFac = p}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro C
  obtain ⟨r, hrC, hr⟩ := Nat.exists_infinite_primes (max (C+1) 5)
  have hr5 : 5 ≤ r := (le_max_right _ _).trans hrC
  have hrgt : C < r := by have := (le_max_left (C+1) 5).trans hrC; omega
  let _ : Fact r.Prime := ⟨hr⟩
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 r).mp (by
      simpa only [Nat.cast_ofNat] using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have h3 : (3 : ZMod r) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 r).mp (by
      simpa only [Nat.cast_ofNat] using hz)
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  let e := r-1
  have he : 0 < e := by dsimp [e]; omega
  have hgap : (2 : ℕ)^e < 3^e := Nat.pow_lt_pow_left (by decide) he.ne'
  have hpos : 0 < (3^e - 2^e : ℕ) := by omega
  have hd : r ∣ 3^e - 2^e := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hgap.le, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_ofNat]
    dsimp [e]
    rw [ZMod.pow_card_sub_one_eq_one h3, ZMod.pow_card_sub_one_eq_one h2, sub_self]
  have hrle := Nat.le_of_dvd hpos hd
  let p := (3^e - 2^e : ℕ).maxPrimeFac
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt _ (by omega)
  have hrp : r ≤ p := Nat.le_maxPrimeFac hpos.ne' hr hd
  exact ⟨p, ⟨hp, by omega, e, he, rfl⟩, by omega⟩

theorem infinite_signed_escape_targets :
    {p : ℕ | p.Prime ∧ 3 < p ∧ ∀ H : ℕ, p ≤ H →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (2^a * 3^b : ℕ).maxPrimeFac = 3 ∧
        p ∣ 2^a * 3^b - 1 ∧
        ∀ r : ℕ, r.Prime → p < r → r ≤ H → ¬ r ∣ 2^a * 3^b - 1}.Infinite := by
  apply infinite_signed_axis.mono
  intro p hp
  obtain ⟨e, he, hmax⟩ := hp.2.2
  refine ⟨hp.1, hp.2.1, ?_⟩
  intro H hpH
  have hgap : (2 : ℕ)^e < 3^e := Nat.pow_lt_pow_left (by decide) he.ne'
  obtain ⟨a, ha, hmix, hd, havoid⟩ :=
    signed_escape p e e H hp.1 hp.2.1 he he hgap hmax hpH
  exact ⟨a, e, ha, he, hmix, hd, havoid⟩

/-- The signed seed 81-2=79 avoids every bounded larger-prime cover. -/
theorem escape_79 (H : ℕ) (hH : 79 ≤ H) :
    ∃ a : ℕ, 0 < a ∧ (2^a * 3^4 : ℕ).maxPrimeFac = 3 ∧
      79 ∣ 2^a * 3^4 - 1 ∧
      ∀ r : ℕ, r.Prime → 79 < r → r ≤ H → ¬ r ∣ 2^a * 3^4 - 1 :=
  signed_escape 79 1 4 H (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) hH

theorem order_two_79 : orderOf (2 : ZMod 79) = 39 := by
  have hd := orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod 79)^39 = 1)
  have ht : ∀ d : Fin 40, d.val ∣ 39 → d.val ≠ 39 →
      d.val ∣ 3 ∨ d.val ∣ 13 := by decide +kernel
  by_contra he
  rcases ht ⟨orderOf (2 : ZMod 79), Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd he with h | h
  · exact (by decide : (2 : ZMod 79)^3 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp h)
  · exact (by decide : (2 : ZMod 79)^13 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp h)

theorem order_three_79 : orderOf (3 : ZMod 79) = 78 := by
  have hd := orderOf_dvd_of_pow_eq_one (by decide : (3 : ZMod 79)^78 = 1)
  have ht : ∀ d : Fin 79, d.val ∣ 78 → d.val ≠ 78 →
      d.val ∣ 39 ∨ d.val ∣ 26 ∨ d.val ∣ 6 := by decide +kernel
  by_contra he
  rcases ht ⟨orderOf (3 : ZMod 79), Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd he with h | h | h
  · exact (by decide : (3 : ZMod 79)^39 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp h)
  · exact (by decide : (3 : ZMod 79)^26 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp h)
  · exact (by decide : (3 : ZMod 79)^6 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp h)

theorem order_blocker (x p r e b : ℕ) (hx : 2 ≤ x) (hb : 0 < b)
    (hr : r.Prime) (hpr : p < r) (hord : orderOf (x : ZMod p) = e)
    (hblock : (x : ZMod r)^e = 1) : (x^b-1).maxPrimeFac ≠ p := by
  intro hm
  have hd : p ∣ x^b-1 := hm ▸ Nat.maxPrimeFac_dvd
  have hxb : x ≤ x^b := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < x) (by omega : 1 ≤ b)
  have hx1 : 1 ≤ x^b := by omega
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_sub hx1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hz
  have hed := orderOf_dvd_of_pow_eq_one hz
  rw [hord] at hed
  obtain ⟨k,hk⟩ := hed
  have hrpow : (x : ZMod r)^b = 1 := by rw [hk,pow_mul,hblock,one_pow]
  have hrd : r ∣ x^b-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hx1,Nat.cast_pow,Nat.cast_one,hrpow,sub_self]
  have hle := Nat.le_maxPrimeFac (by omega : x^b-1 ≠ 0) hr hrd
  rw [hm] at hle
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pure_axes_exclude_79 (b : ℕ) (hb : 0 < b) :
    (2^b-1 : ℕ).maxPrimeFac ≠ 79 ∧ (3^b-1 : ℕ).maxPrimeFac ≠ 79 := by
  constructor
  · apply order_blocker 2 79 8191 39 b (by decide) hb
    · norm_num
    · decide
    · simpa only [Nat.cast_ofNat] using order_two_79
    · decide
  · apply order_blocker 3 79 157 78 b (by decide) hb
    · decide
    · decide
    · simpa only [Nat.cast_ofNat] using order_three_79
    · decide

#print axioms factorial_two
#print axioms lift_exp_positive
#print axioms signed_window_iff
#print axioms mixed_max_three
#print axioms signed_escape
#print axioms infinite_signed_axis
#print axioms infinite_signed_escape_targets
#print axioms escape_79
#print axioms order_two_79
#print axioms order_three_79
#print axioms order_blocker
#print axioms pure_axes_exclude_79
end Erdos649Signed

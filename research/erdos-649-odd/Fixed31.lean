/-
The finite arithmetic part of the fixed (31,3) exclusion.
The global smooth-neighbor completeness bound is explicit, not a global assumption. It is proved externally using the Størmer–Lehmer enumeration, documented
in Fixed31.md. This module does not formalize that analytic/arithmetic bound.
-/
import PrimitiveRayNormalForm

set_option autoImplicit false
set_option warningAsError true

namespace Erdos649Fixed31
open Erdos649Rays

def limit : ℕ := 1611308700

def blocker (i : Fin 7) : ℕ :=
  match i.val with
  | 0 => 47
  | 1 => 47
  | 2 => 43
  | 3 => 2194337
  | 4 => 2833
  | 5 => 223
  | _ => 1151

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blocker_table :
    ∀ a : Fin 31, ∀ b : Fin 20, 0 < b.val →
      base a.val b.val ≤ limit → 31 ∣ base a.val b.val - 1 →
      ∃ i : Fin 7, blocker i ∣ base a.val b.val - 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blocker_no_small_factor :
    ∀ i : Fin 7, 1 < blocker i ∧
      ∀ d : Fin 32, 1 < d.val → ¬ d.val ∣ blocker i := by
  decide +kernel

theorem larger_prime_divisor (n : ℕ) (hn : n ≠ 0) (i : Fin 7)
    (hi : blocker i ∣ n) : 31 < n.maxPrimeFac := by
  obtain ⟨hbig, hsmall⟩ := blocker_no_small_factor i
  obtain ⟨s, hs, hsr⟩ := Nat.exists_prime_and_dvd (by omega : blocker i ≠ 1)
  have hs31 : 31 < s := by
    by_contra! hle
    exact hsmall ⟨s, by omega⟩ hs.one_lt hsr
  exact hs31.trans_le (Nat.le_maxPrimeFac hn hs (dvd_trans hsr hi))

theorem exponent_bounds (a b : ℕ) (h : base a b ≤ limit) :
    a < 31 ∧ b < 20 := by
  have ha1 : 1 ≤ (2 : ℕ) ^ a := one_le_pow₀ (by decide)
  have hb1 : 1 ≤ (3 : ℕ) ^ b := one_le_pow₀ (by decide)
  have ha : 2 ^ a ≤ base a b := by
    unfold base
    simpa only [mul_one] using Nat.mul_le_mul_left (2 ^ a) hb1
  have hb : 3 ^ b ≤ base a b := by
    unfold base
    simpa only [one_mul] using Nat.mul_le_mul_right (3 ^ b) ha1
  have h2 : limit < 2 ^ 31 := by decide
  have h3 : limit < 3 ^ 20 := by decide
  constructor
  · by_contra! hge
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    exact (not_le_of_gt h2) (hh.trans (ha.trans h))
  · by_contra! hge
    have hh := Nat.pow_le_pow_right (by decide : 0 < 3) hge
    exact (not_le_of_gt h3) (hh.trans (hb.trans h))

/-- Bounded actual mixed-power exclusion, not a scan over a chosen exponent range. -/
theorem bounded_mixed_exclusion (a b : ℕ) (hb : 0 < b)
    (hbound : base a b ≤ limit) :
    (base a b - 1).maxPrimeFac ≠ 31 := by
  intro he
  obtain ⟨ha, hb20⟩ := exponent_bounds a b hbound
  have hdiv : 31 ∣ base a b - 1 := he ▸ Nat.maxPrimeFac_dvd
  obtain ⟨i, hi⟩ := blocker_table ⟨a, ha⟩ ⟨b, hb20⟩ hb hbound hdiv
  have hpos := base_ge_three a b hb
  have h := larger_prime_divisor (base a b - 1) (by omega) i hi
  omega

theorem bounded_endpoint_exclusion (n : ℕ) (hbound : n + 1 ≤ limit)
    (hnext : (n + 1).maxPrimeFac = 3) : n.maxPrimeFac ≠ 31 := by
  obtain ⟨a, b, hb, heq⟩ := (exact_three_factor (n + 1)).mp hnext
  have hle : base a b ≤ limit := by omega
  have h := bounded_mixed_exclusion a b hb hle
  have hn : base a b - 1 = n := by omega
  rw [hn] at h
  exact h

/-- The precise remaining Lean dependency is the classical smooth-neighbor
completeness bound, supplied explicitly as a hypothesis. -/
theorem fixed31_of_complete_bound
    (complete : ∀ n : ℕ, n.maxPrimeFac ≤ 31 →
      (n + 1).maxPrimeFac ≤ 31 → n + 1 ≤ limit) :
    ¬ ∃ n : ℕ, n.maxPrimeFac = 31 ∧ (n + 1).maxPrimeFac = 3 := by
  rintro ⟨n, hn, hs⟩
  have hbound := complete n hn.le (hs.le.trans (by decide))
  exact bounded_endpoint_exclusion n hbound hs hn

#print axioms blocker_table
#print axioms blocker_no_small_factor
#print axioms larger_prime_divisor
#print axioms exponent_bounds
#print axioms bounded_mixed_exclusion
#print axioms bounded_endpoint_exclusion
#print axioms fixed31_of_complete_bound
end Erdos649Fixed31

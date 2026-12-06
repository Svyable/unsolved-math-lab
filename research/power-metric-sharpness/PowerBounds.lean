/-
Copyright 2026 Svyable contributors.
Licensed under the Apache License, Version 2.0.
-/
import Lean

namespace PowerBounds

/-- Arithmetic interface: d is positive original distance and D its rounded-up
power distance. No graph metric or geodesic existence is asserted in this file. -/
theorem lower (k d D p : Nat) (h : k * (D - 1) < d) (hp : d + 1 ≤ p) :
    k * (D - 1) + 2 ≤ p := by omega

theorem square_lower (d D p : Nat) (hD : 0 < D)
    (h : 2 * (D - 1) < d) (hp : d + 1 ≤ p) : 2 * D ≤ p := by omega

/-- On the double broom p = d + 2k + 1; compare its path order with
any rational slope a / b greater than k and any fixed downward offset C / b.
Here C is the numerator of the subtracted offset. -/
theorem defeats_affine (k d D p a b C : Nat) (hround : d ≤ k * D)
    (hp : p = d + 2 * k + 1) (ha : b * k < a)
    (hlarge : b * (2 * k + 1) + C < D) : b * p + C < a * D := by
  have hle : b * p ≤ (b * k) * D + b * (2 * k + 1) := by
    have hz : p ≤ k * D + (2 * k + 1) := by omega
    have hmul := Nat.mul_le_mul_left b hz
    simpa only [Nat.mul_add, ← Nat.mul_assoc] using hmul
  have ha' : b * k + 1 ≤ a := by omega
  have hmul := Nat.mul_le_mul_right D ha'
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- Original-metric comparison on a family of path order d + B. -/
theorem defeats_original (d p B a b C : Nat) (hp : p = d + B)
    (ha : b < a) (hlarge : b * B + C < d) : b * p + C < a * d := by
  have ha' : b + 1 ≤ a := by omega
  have hmul := Nat.mul_le_mul_right d ha'
  rw [Nat.add_mul, Nat.one_mul] at hmul
  rw [hp, Nat.mul_add]
  omega

end PowerBounds
#print axioms PowerBounds.lower
#print axioms PowerBounds.square_lower
#print axioms PowerBounds.defeats_affine
#print axioms PowerBounds.defeats_original

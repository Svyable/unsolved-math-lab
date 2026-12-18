/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Authors: Sven Hardy Benson
-/
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Carry-safe Sidon collisions for a weighted-parabola lift

This file formalizes the finite, integer collision mechanism. It does not
formalize the asymptotic density input or assert a result about all Sidon sets.
-/

namespace SidonWeightedParabola

/-- Two residues occupy the same quarter bin. -/
def SameQuarter (p a b : ℤ) : Prop :=
  ∃ k : ℤ, k * p ≤ 4 * a ∧ 4 * a < k * p + p ∧
    k * p ≤ 4 * b ∧ 4 * b < k * p + p

theorem eq_of_emod_eq_of_small_diff {p x y : ℤ} (hp : 0 < p)
    (hm : x % p = y % p) (hxy : x - y < p) (hyx : y - x < p) : x = y := by
  have hzero : (x - y) % p = 0 := by
    rw [Int.sub_emod, hm, sub_self, Int.zero_emod]
  have he := Int.emod_add_ediv_mul (x - y) p
  rw [hzero, zero_add, mul_comm _ p] at he
  have hlow : 0 ≤ (x - y) / p := by
    by_contra hn
    have hn' : (x - y) / p ≤ -1 := by omega
    have hh := mul_le_mul_of_nonneg_left hn' hp.le
    rw [he, mul_neg_one] at hh
    omega
  have hhigh : (x - y) / p ≤ 0 := by
    by_contra hn
    have hn' : 1 ≤ (x - y) / p := by omega
    have hh := mul_le_mul_of_nonneg_left hn' hp.le
    rw [he, mul_one] at hh
    omega
  have hq : (x - y) / p = 0 := le_antisymm hhigh hlow
  rw [hq, mul_zero] at he
  omega

/-- Two carry-safe cuts turn equality modulo p into equality over the integers. -/
theorem sum_eq_of_sameQuarter {p a b c d : ℤ} (hp : 0 < p)
    (hac : SameQuarter p a c) (hbd : SameQuarter p b d)
    (hm : (a + b) % p = (c + d) % p) : a + b = c + d := by
  rcases hac with ⟨k, hka, hak, hkc, hck⟩
  rcases hbd with ⟨l, hlb, hbl, hld, hdl⟩
  exact eq_of_emod_eq_of_small_diff hp hm (by omega) (by omega)

/-- The integer lift records a type and two modular moments. -/
def mark (p C D b t : ℤ) : ℤ :=
  b * D + (b * t) % p + C * (b * t ^ 2 % p)

/-- The four progression offsets give an exact collision when both moment cuts
stay within their respective bins. -/
theorem progression_collision {p C D z s : ℤ} (hp : 0 < p)
    (h₁ : SameQuarter p (4 * (z + 18 * s) % p) (4 * z % p))
    (h₂ : SameQuarter p (9 * (z + 5 * s) % p) (9 * (z + 13 * s) % p))
    (h₃ : SameQuarter p (4 * (z + 18 * s) ^ 2 % p) (4 * z ^ 2 % p))
    (h₄ : SameQuarter p (9 * (z + 5 * s) ^ 2 % p) (9 * (z + 13 * s) ^ 2 % p)) :
    mark p C D 4 (z + 18 * s) + mark p C D 9 (z + 5 * s) =
      mark p C D 4 z + mark p C D 9 (z + 13 * s) := by
  have hlinear := sum_eq_of_sameQuarter hp h₁ h₂ (by
    rw [← Int.add_emod, ← Int.add_emod]
    congr 1
    ring)
  have hquadratic := sum_eq_of_sameQuarter hp h₃ h₄ (by
    rw [← Int.add_emod, ← Int.add_emod]
    congr 1
    ring)
  unfold mark
  linear_combination hlinear + C * hquadratic

/-- Equality of quarter labels supplies the exact no-carry premises. -/
theorem sameQuarter_of_label {p a b : ℤ} (hp : 0 < p)
    (h : (4 * a) / p = (4 * b) / p) : SameQuarter p a b := by
  have ha := Int.emod_add_ediv_mul (4 * a) p
  have hb := Int.emod_add_ediv_mul (4 * b) p
  have ha₀ := Int.emod_nonneg (4 * a) hp.ne'
  have ha₁ := Int.emod_lt_of_pos (4 * a) hp
  have hb₀ := Int.emod_nonneg (4 * b) hp.ne'
  have hb₁ := Int.emod_lt_of_pos (4 * b) hp
  rw [← h] at hb
  exact ⟨(4 * a) / p, by omega, by omega, by omega, by omega⟩

/-- Fix a radix wide enough to separate both the moments and the types. -/
def packed (p b t : ℤ) : ℤ := mark p (4 * p + 1) (4 * p * (4 * p + 2)) b t

theorem packed_bounds {p b t : ℤ} (hp : 0 < p) :
    b * (4 * p * (4 * p + 2)) ≤ packed p b t ∧
      packed p b t < (b + 1) * (4 * p * (4 * p + 2)) := by
  have h₁ := Int.emod_nonneg (b * t) hp.ne'
  have h₂ := Int.emod_nonneg (b * t ^ 2) hp.ne'
  have h₃ := Int.emod_lt_of_pos (b * t) hp
  have h₄ := Int.emod_lt_of_pos (b * t ^ 2) hp
  have hC : 0 ≤ 4 * p + 1 := by omega
  have hl := mul_nonneg hC h₂
  have hu := mul_le_mul_of_nonneg_left h₄.le hC
  have hs := mul_nonneg hp.le hp.le
  unfold packed mark
  constructor <;> nlinarith only [h₁, h₃, hl, hu, hp, hs]

theorem packed_four_inj {p t u : ℤ} (hp : 19 < p) (hprime : Prime p)
    (ht : 0 ≤ t) (htu : t < p) (hu : 0 ≤ u) (huu : u < p)
    (h : packed p 4 t = packed p 4 u) : t = u := by
  have hp₀ : 0 < p := by omega
  have htp := Int.emod_lt_of_pos (4 * t) hp₀
  have hup := Int.emod_lt_of_pos (4 * u) hp₀
  have ht₀ := Int.emod_nonneg (4 * t) hp₀.ne'
  have hu₀ := Int.emod_nonneg (4 * u) hp₀.ne'
  have he := congrArg (fun x : ℤ => (x - 4 * (4 * p * (4 * p + 2))) % (4 * p + 1)) h
  change (mark p (4 * p + 1) (4 * p * (4 * p + 2)) 4 t - _) % _ =
    (mark p (4 * p + 1) (4 * p * (4 * p + 2)) 4 u - _) % _ at he
  unfold mark at he
  simp only [add_assoc, add_sub_cancel_left, Int.add_mul_emod_self_left] at he
  rw [Int.emod_eq_of_lt ht₀ (by omega), Int.emod_eq_of_lt hu₀ (by omega)] at he
  have hz : (4 * (t - u)) % p = 0 := by
    rw [mul_sub, Int.sub_emod, he, sub_self, Int.zero_emod]
  rcases hprime.dvd_mul.mp (Int.dvd_iff_emod_eq_zero.mpr hz) with h₀ | h₁
  · have habs : (4 : ℤ) % p = 4 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.dvd_iff_emod_eq_zero, habs] at h₀
    omega
  · have hh := Int.dvd_iff_emod_eq_zero.mp h₁
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hz₀ : (t - u + p) % p = 0 := by
        rw [Int.add_emod, hh, Int.emod_self, zero_add, Int.zero_emod]
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at hz₀
      omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hh
      omega

/-- The application to a monochromatic progression produces different unordered pairs. -/
theorem distinct_progression_collision {p z s : ℤ}
    (hp : 19 < p) (hprime : Prime p) (hs : 0 < s) (hz : 0 ≤ z) (hend : z + 18 * s < p)
    (h₁ : SameQuarter p (4 * (z + 18 * s) % p) (4 * z % p))
    (h₂ : SameQuarter p (9 * (z + 5 * s) % p) (9 * (z + 13 * s) % p))
    (h₃ : SameQuarter p (4 * (z + 18 * s) ^ 2 % p) (4 * z ^ 2 % p))
    (h₄ : SameQuarter p (9 * (z + 5 * s) ^ 2 % p) (9 * (z + 13 * s) ^ 2 % p)) :
    let x := packed p 4 (z + 18 * s)
    let y := packed p 9 (z + 5 * s)
    let u := packed p 4 z
    let v := packed p 9 (z + 13 * s)
    x + y = u + v ∧ x ≠ u ∧ x ≠ v := by
  have hp₀ : 0 < p := by omega
  dsimp only
  refine ⟨progression_collision hp₀ h₁ h₂ h₃ h₄, ?_, ?_⟩
  · intro he
    have h := packed_four_inj hp hprime (by omega) hend hz (by omega) he
    omega
  · have hx := (packed_bounds (b := 4) (t := z + 18 * s) hp₀).2
    have hv := (packed_bounds (b := 9) (t := z + 13 * s) hp₀).1
    have hD : 0 < 4 * p * (4 * p + 2) := mul_pos (by omega) (by omega)
    omega

/-- Quarter labels for both moments of the two types used in the collision. -/
def color (p t : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (((4 * (4 * t % p)) / p, (4 * (4 * t ^ 2 % p)) / p),
    ((4 * (9 * t % p)) / p, (4 * (9 * t ^ 2 % p)) / p))

/-- Sidon uniqueness on the full image excludes a monochromatic 19-term
progression in the parameters. Only four of its points enter the certificate. -/
theorem no_mono_progression_of_unique_sums {p z s : ℤ} {T A : Set ℤ}
    (hp : 19 < p) (hprime : Prime p) (hs : 0 < s)
    (hT : ∀ t ∈ T, 0 ≤ t ∧ t < p)
    (himage : ∀ t ∈ T, packed p 4 t ∈ A ∧ packed p 9 t ∈ A)
    (hSidon : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A,
      x + y = u + v → x = u ∨ x = v)
    (hpar : ∀ k : ℤ, 0 ≤ k → k ≤ 18 → z + k * s ∈ T)
    (hmono : ∀ k : ℤ, 0 ≤ k → k ≤ 18 → color p (z + k * s) = color p z) :
    False := by
  have hp₀ : 0 < p := by omega
  have p₀ : z ∈ T := by simpa using hpar 0 (by decide) (by decide)
  have p₁ := hpar 18 (by decide) (by decide)
  have p₂ := hpar 5 (by decide) (by decide)
  have p₃ := hpar 13 (by decide) (by decide)
  have hm₁ := hmono 18 (by decide) (by decide)
  have hm₂ := (hmono 5 (by decide) (by decide)).trans (hmono 13 (by decide) (by decide)).symm
  have h₁ := sameQuarter_of_label hp₀ (congrArg (fun c => c.1.1) hm₁)
  have h₂ := sameQuarter_of_label hp₀ (congrArg (fun c => c.2.1) hm₂)
  have h₃ := sameQuarter_of_label hp₀ (congrArg (fun c => c.1.2) hm₁)
  have h₄ := sameQuarter_of_label hp₀ (congrArg (fun c => c.2.2) hm₂)
  obtain ⟨he, hn₁, hn₂⟩ :=
    distinct_progression_collision hp hprime hs (hT _ p₀).1 (hT _ p₁).2 h₁ h₂ h₃ h₄
  exact (hSidon _ (himage _ p₁).1 _ (himage _ p₂).2
    _ (himage _ p₀).1 _ (himage _ p₃).2 he).elim hn₁ hn₂

/-- The four actual quarter labels needed for the p=101 control match. -/
theorem exact_same_color_101 :
    (4 * (4 * 56 % (101 : ℤ))) / 101 = (4 * (4 * 2 % (101 : ℤ))) / 101 ∧
    (4 * (9 * 17 % (101 : ℤ))) / 101 = (4 * (9 * 41 % (101 : ℤ))) / 101 ∧
    (4 * (4 * 56 ^ 2 % (101 : ℤ))) / 101 = (4 * (4 * 2 ^ 2 % (101 : ℤ))) / 101 ∧
    (4 * (9 * 17 ^ 2 % (101 : ℤ))) / 101 = (4 * (9 * 41 ^ 2 % (101 : ℤ))) / 101 := by
  decide

/-- The p=101 positive control: two genuinely different pairs of marks collide. -/
theorem exact_collision_101 :
    let x := mark 101 405 164024 4 56
    let y := mark 101 405 164024 9 17
    let u := mark 101 405 164024 4 2
    let v := mark 101 405 164024 9 41
    x + y = u + v ∧ x ≠ u ∧ x ≠ v := by
  decide

/-- Modular agreement does not suffice once the same-quarter condition is dropped. -/
theorem no_unconditional_lift_23 :
    mark 23 93 8648 4 18 + mark 23 93 8648 9 5 ≠
      mark 23 93 8648 4 0 + mark 23 93 8648 9 13 := by
  decide

#print axioms no_mono_progression_of_unique_sums
#print axioms distinct_progression_collision
#print axioms sameQuarter_of_label
#print axioms progression_collision
#print axioms exact_same_color_101
#print axioms exact_collision_101
#print axioms no_unconditional_lift_23

end SidonWeightedParabola


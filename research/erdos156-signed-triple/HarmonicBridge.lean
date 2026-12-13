module
public import FiniteMoments
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

namespace Erdos156MomentDeficit

open scoped BigOperators

variable {α K : Type*} [Field K]

/-- Finite weighted expectation over any linearly ordered field. -/
def harmonicExpect (s : Finset α) (w f : α → K) : K :=
  ∑ a ∈ s, w a * f a

theorem harmonicExpect_add (s : Finset α) (w f g : α → K) :
    harmonicExpect s w (fun a ↦ f a + g a) =
      harmonicExpect s w f + harmonicExpect s w g := by
  simp [harmonicExpect, mul_add, Finset.sum_add_distrib]

theorem harmonicExpect_sub (s : Finset α) (w f g : α → K) :
    harmonicExpect s w (fun a ↦ f a - g a) =
      harmonicExpect s w f - harmonicExpect s w g := by
  simp [harmonicExpect, mul_sub, Finset.sum_sub_distrib]

theorem harmonicExpect_mul_const (s : Finset α) (w f : α → K) (c : K) :
    harmonicExpect s w (fun a ↦ f a * c) = harmonicExpect s w f * c := by
  simp [harmonicExpect, ← mul_assoc, Finset.sum_mul]

theorem harmonicExpect_const_mul (s : Finset α) (w f : α → K) (c : K) :
    harmonicExpect s w (fun a ↦ c * f a) = c * harmonicExpect s w f := by
  simp_rw [mul_comm c, harmonicExpect_mul_const]

theorem harmonicExpect_const (s : Finset α) (w : α → K)
    (hm : ∑ a ∈ s, w a = 1) (c : K) :
    harmonicExpect s w (fun _ ↦ c) = c := by
  simp [harmonicExpect, ← Finset.sum_mul, hm]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem harmonicExpect_nonneg (s : Finset α) (w f : α → K)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hf : ∀ a ∈ s, 0 ≤ f a) :
    0 ≤ harmonicExpect s w f :=
  Finset.sum_nonneg fun a ha ↦ mul_nonneg (hw a ha) (hf a ha)

theorem harmonicExpect_jensen_sq (s : Finset α) (w f : α → K)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hm : ∑ a ∈ s, w a = 1) :
    harmonicExpect s w f ^ 2 ≤ harmonicExpect s w (fun a ↦ f a ^ 2) := by
  have hn := harmonicExpect_nonneg s w (fun a ↦ (f a - harmonicExpect s w f) ^ 2)
    hw (fun _ _ ↦ sq_nonneg _)
  have he : (fun a ↦ (f a - harmonicExpect s w f) ^ 2) =
      (fun a ↦ f a ^ 2 - 2 * harmonicExpect s w f * f a +
        harmonicExpect s w f ^ 2) := by
    funext a
    ring
  rw [he] at hn
  simp only [harmonicExpect_add, harmonicExpect_sub, harmonicExpect_const_mul,
    harmonicExpect_const s w hm] at hn
  nlinarith only [hn]

/-- Squared two-harmonic inequality on the unit disk. No trigonometry is needed.
If (u,v) are the real and imaginary components of the first phase, the
second phase has components (u²-v²,2uv). The bound follows from Jensen
along the mean vector and a two-dimensional Lagrange identity. -/
theorem harmonic_second_sq_lower (s : Finset α) (w u v : α → K)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∑ i ∈ s, w i = 1)
    (hunit : ∀ i ∈ s, u i ^ 2 + v i ^ 2 ≤ 1) :
    let a := harmonicExpect s w u
    let b := harmonicExpect s w v
    let c := harmonicExpect s w (fun i ↦ u i ^ 2 - v i ^ 2)
    let d := harmonicExpect s w (fun i ↦ 2 * u i * v i)
    1 / 2 ≤ a ^ 2 + b ^ 2 →
      (2 * (a ^ 2 + b ^ 2) - 1) ^ 2 ≤ c ^ 2 + d ^ 2 := by
  intro a b c d ht
  have hmean : harmonicExpect s w (fun i ↦ a * u i + b * v i) = a ^ 2 + b ^ 2 := by
    rw [harmonicExpect_add, harmonicExpect_const_mul, harmonicExpect_const_mul]
    change a * a + b * b = _
    ring
  have hj := harmonicExpect_jensen_sq s w (fun i ↦ a * u i + b * v i) hw hm
  rw [hmean] at hj
  have hcircle : harmonicExpect s w (fun i ↦ u i ^ 2 + v i ^ 2) ≤ 1 := by
    have h := harmonicExpect_nonneg s w (fun i ↦ 1 - (u i ^ 2 + v i ^ 2)) hw
      (fun i hi ↦ sub_nonneg.mpr (hunit i hi))
    rw [harmonicExpect_sub, harmonicExpect_const s w hm] at h
    linarith only [h]
  have heq : (fun i ↦ 2 * (a * u i + b * v i) ^ 2) =
      (fun i ↦ (a ^ 2 + b ^ 2) * (u i ^ 2 + v i ^ 2) +
        (a ^ 2 - b ^ 2) * (u i ^ 2 - v i ^ 2) +
        (2 * a * b) * (2 * u i * v i)) := by
    funext i
    ring
  have he := congrArg (harmonicExpect s w) heq
  rw [harmonicExpect_const_mul, harmonicExpect_add, harmonicExpect_add,
    harmonicExpect_const_mul, harmonicExpect_const_mul, harmonicExpect_const_mul] at he
  change 2 * harmonicExpect s w (fun i ↦ (a * u i + b * v i) ^ 2) =
    (a ^ 2 + b ^ 2) * harmonicExpect s w (fun i ↦ u i ^ 2 + v i ^ 2) +
      (a ^ 2 - b ^ 2) * c + (2 * a * b) * d at he
  have ht0 : 0 ≤ a ^ 2 + b ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hcircle ht0
  have hproj : (a ^ 2 + b ^ 2) * (2 * (a ^ 2 + b ^ 2) - 1) ≤
      (a ^ 2 - b ^ 2) * c + (2 * a * b) * d := by
    nlinarith only [he, hj, hmul]
  have hl : 0 ≤ (a ^ 2 + b ^ 2) * (2 * (a ^ 2 + b ^ 2) - 1) :=
    mul_nonneg ht0 (by linarith only [ht])
  have hsq := mul_le_mul hproj hproj hl (le_trans hl hproj)
  have hcs : ((a ^ 2 - b ^ 2) * c + (2 * a * b) * d) ^ 2 ≤
      (a ^ 2 + b ^ 2) ^ 2 * (c ^ 2 + d ^ 2) := by
    nlinarith only [sq_nonneg ((a ^ 2 - b ^ 2) * d - (2 * a * b) * c)]
  by_contra hbad
  have hpos : 0 < (a ^ 2 + b ^ 2) ^ 2 := pow_pos (by linarith only [ht]) 2
  have hcontra := mul_lt_mul_of_pos_left (lt_of_not_ge hbad) hpos
  nlinarith only [hsq, hcs, hcontra]

theorem harmonic_cube_mono (x y : K) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ 3 ≤ y ^ 3 := by
  have hy := hx.trans hxy
  have h := mul_nonneg (sub_nonneg.mpr hxy)
    (add_nonneg (add_nonneg (sq_nonneg y) (mul_nonneg hy hx)) (sq_nonneg x))
  nlinarith only [h]

/-- The exact scalar contradiction for TV at most 1/35.
a and b represent squared moduli of the first and second source harmonics.
The first and second harmonics of the triple law have squared moduli a³,b³.
The grid and TV estimates must be established separately. -/
theorem harmonic_scalar_gap (a b : K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfirst : (223 / 385 : K) ^ 2 ≤ a ^ 3)
    (hsecond : b ^ 3 ≤ (2 / 35 : K) ^ 2)
    (hlink : 1 / 2 ≤ a → (2 * a - 1) ^ 2 ≤ b) : False := by
  have halow : (25 / 36 : K) ≤ a := by
    by_contra h
    have hmono := harmonic_cube_mono a (25 / 36) ha (le_of_lt (lt_of_not_ge h))
    have hnum : ((25 / 36 : K) ^ 3) < (223 / 385 : K) ^ 2 := by norm_num
    exact (not_lt_of_ge (hfirst.trans hmono)) hnum
  have haHalf : (1 / 2 : K) ≤ a := by linarith only [halow]
  have hsq : (7 / 18 : K) ^ 2 ≤ (2 * a - 1) ^ 2 := by
    have hh := mul_nonneg (show 0 ≤ 2 * a - 1 - 7 / 18 by linarith only [halow])
      (show 0 ≤ 2 * a - 1 + 7 / 18 by linarith only [halow])
    nlinarith only [hh]
  have hblow := hsq.trans (hlink haHalf)
  have hc := harmonic_cube_mono ((7 / 18 : K) ^ 2) b (sq_nonneg _) hblow
  have hnum : (2 / 35 : K) ^ 2 < ((7 / 18 : K) ^ 2) ^ 3 := by norm_num
  have _hbn : 0 ≤ b := hb
  exact (not_lt_of_ge (hc.trans hsecond)) hnum

end Erdos156MomentDeficit

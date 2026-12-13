module
public import HarmonicBridge
public import SidonGap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Erdos156MomentDeficit
open scoped BigOperators ComplexConjugate
variable {α β : Type*}

/-- Rational weights are embedded through the real subfield of the complexes. -/
def fourierCast : ℚ →+* ℂ := Complex.ofRealHom.comp (Rat.castHom ℝ)

def complexExpect (s : Finset α) (w : α → ℚ) (z : α → ℂ) : ℂ :=
  ∑ a ∈ s, fourierCast (w a) * z a

def fourierPhase (t : ℝ) (x : ℚ) : ℂ :=
  Complex.exp (Complex.I * ((t * (x : ℝ) : ℝ) : ℂ))

theorem fourierPhase_add (t : ℝ) (x y : ℚ) :
    fourierPhase t (x + y) = fourierPhase t x * fourierPhase t y := by
  unfold fourierPhase
  push_cast
  rw [mul_add, Complex.exp_add]
  congr 2 <;> ring

theorem fourierPhase_neg (t : ℝ) (x : ℚ) :
    fourierPhase t (-x) = conj (fourierPhase t x) := by
  unfold fourierPhase
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  congr 1
  ring

theorem fourierPhase_double (t : ℝ) (x : ℚ) :
    fourierPhase (2 * t) x = fourierPhase t x ^ 2 := by
  rw [pow_two, ← Complex.exp_add]
  unfold fourierPhase
  push_cast
  congr 1
  ring

theorem fourierPhase_norm (t : ℝ) (x : ℚ) : ‖fourierPhase t x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal (t * (x : ℝ))

theorem complexExpect_conj (s : Finset α) (w : α → ℚ) (z : α → ℂ) :
    complexExpect s w (fun a ↦ conj (z a)) = conj (complexExpect s w z) := by
  simp [complexExpect, map_sum, map_mul, fourierCast]

/-- The finite pushforward identity is proved for complex tests, retaining all
fiber multiplicities of the original rational law. -/
theorem complexExpect_push [DecidableEq β]
    (s : Finset α) (T : Finset β) (w : α → ℚ) (g : α → β) (F : β → ℂ)
    (hmap : ∀ a ∈ s, g a ∈ T) :
    complexExpect T (pushWeight s w g) F =
      complexExpect s w (fun a ↦ F (g a)) := by
  unfold complexExpect pushWeight
  simp_rw [map_sum, Finset.sum_mul]
  calc
    (∑ b ∈ T, ∑ a ∈ s.filter (fun a ↦ g a = b), fourierCast (w a) * F b) =
        ∑ b ∈ T, ∑ a ∈ s.filter (fun a ↦ g a = b), fourierCast (w a) * F (g a) := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = ∑ a ∈ s, fourierCast (w a) * F (g a) :=
      Finset.sum_fiberwise_of_maps_to hmap _

theorem complexExpect_joint_mul (s : Finset α) (w : α → ℚ)
    (F G H : α → ℂ) :
    complexExpect (jointSupport s s s) (jointWeight w w w)
      (fun p ↦ F p.1 * G p.2.1 * H p.2.2) =
      complexExpect s w F * complexExpect s w G * complexExpect s w H := by
  unfold complexExpect
  calc
    _ = ∑ a ∈ s, ∑ bc ∈ s.product s,
        fourierCast (w a * w bc.1 * w bc.2) * (F a * G bc.1 * H bc.2) :=
      Finset.sum_product' s (s.product s) _
    _ = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s,
        fourierCast (w a * w b * w c) * (F a * G b * H c) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_product' s s _
    _ = _ := by
      simp only [map_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      ring

/-- Characteristic function of the actual signed pushforward law, on a common
finite support. No distributional approximation or independence assumption is
hidden: the weights are the existing concrete product weights. -/
theorem signed_fourier_factor (s : Finset α) (w f : α → ℚ)
    (T : Finset ℚ) (hT : signedSupport s f ⊆ T) (t : ℝ) :
    complexExpect T (signedWeight s w f) (fourierPhase t) =
      complexExpect s w (fun a ↦ fourierPhase t (f a)) *
      complexExpect s w (fun a ↦ fourierPhase t (f a)) *
      conj (complexExpect s w (fun a ↦ fourierPhase t (f a))) := by
  unfold signedWeight
  rw [complexExpect_push (jointSupport s s s) T (jointWeight w w w)
    (signedValue f) (fourierPhase t)
    (fun _ hp ↦ hT (Finset.mem_image_of_mem (signedValue f) hp))]
  rw [← complexExpect_conj]
  have he : (fun p : α × α × α ↦ fourierPhase t (signedValue f p)) =
    (fun p ↦ fourierPhase t (f p.1) * fourierPhase t (f p.2.1) *
      conj (fourierPhase t (f p.2.2))) := by
    funext p
    simp only [signedValue, sub_eq_add_neg, fourierPhase_add, fourierPhase_neg]
  rw [he, complexExpect_joint_mul]

theorem signed_fourier_norm_cube (s : Finset α) (w f : α → ℚ)
    (T : Finset ℚ) (hT : signedSupport s f ⊆ T) (t : ℝ) :
    ‖complexExpect T (signedWeight s w f) (fourierPhase t)‖ =
      ‖complexExpect s w (fun a ↦ fourierPhase t (f a))‖ ^ 3 := by
  rw [signed_fourier_factor s w f T hT t, norm_mul, norm_mul, Complex.norm_conj]
  ring

theorem complex_norm_components (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem complex_harmonic_link (s : Finset α) (w : α → ℚ) (z : α → ℂ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hm : ∑ a ∈ s, w a = 1)
    (hz : ∀ a ∈ s, ‖z a‖ = 1)
    (ha : 1 / 2 ≤ ‖complexExpect s w z‖ ^ 2) :
    (2 * ‖complexExpect s w z‖ ^ 2 - 1) ^ 2 ≤
      ‖complexExpect s w (fun a ↦ z a ^ 2)‖ ^ 2 := by
  have hrw : ∀ a ∈ s, 0 ≤ (w a : ℝ) := fun a ha' ↦ by exact_mod_cast hw a ha'
  have hrm : ∑ a ∈ s, (w a : ℝ) = 1 := by exact_mod_cast hm
  have hunit : ∀ a ∈ s, (z a).re ^ 2 + (z a).im ^ 2 ≤ 1 := by
    intro a ha'
    rw [← complex_norm_components, hz a ha']
    norm_num
  have h := harmonic_second_sq_lower s (fun a ↦ (w a : ℝ))
    (fun a ↦ (z a).re) (fun a ↦ (z a).im) hrw hrm hunit
  have hre : (complexExpect s w z).re = harmonicExpect s
      (fun a ↦ (w a : ℝ)) (fun a ↦ (z a).re) := by
    simp [complexExpect, harmonicExpect, fourierCast, Complex.mul_re]
  have him : (complexExpect s w z).im = harmonicExpect s
      (fun a ↦ (w a : ℝ)) (fun a ↦ (z a).im) := by
    simp [complexExpect, harmonicExpect, fourierCast, Complex.mul_im]
  have hre2 : (complexExpect s w (fun a ↦ z a ^ 2)).re =
      harmonicExpect s (fun a ↦ (w a : ℝ)) (fun a ↦ (z a).re ^ 2 - (z a).im ^ 2) := by
    simp only [complexExpect, harmonicExpect, Complex.re_sum, fourierCast,
      RingHom.comp_apply, Complex.ofRealHom_eq_coe, Rat.castHom_apply,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, pow_two]
  have him2 : (complexExpect s w (fun a ↦ z a ^ 2)).im =
      harmonicExpect s (fun a ↦ (w a : ℝ)) (fun a ↦ 2 * (z a).re * (z a).im) := by
    simp only [complexExpect, harmonicExpect, Complex.im_sum, fourierCast,
      RingHom.comp_apply, Complex.ofRealHom_eq_coe, Rat.castHom_apply,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, pow_two]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [complex_norm_components, hre, him] at ha
  rw [complex_norm_components, complex_norm_components, hre, him, hre2, him2]
  exact h ha

theorem norm_fourierCast (q : ℚ) : ‖fourierCast q‖ = (|q| : ℚ) := by
  simp [fourierCast, Complex.norm_real, Real.norm_eq_abs]

/-- A complex test bounded by one changes by at most twice the original rational
total variation; no change of TV convention or of underlying probability law. -/
theorem complexExpect_sub_le_two_tv (s : Finset α) (p q : α → ℚ) (z : α → ℂ)
    (hz : ∀ a ∈ s, ‖z a‖ ≤ 1) :
    ‖complexExpect s p z - complexExpect s q z‖ ≤
      2 * (totalVariation s p q : ℝ) := by
  have he : complexExpect s p z - complexExpect s q z =
      ∑ a ∈ s, fourierCast (p a - q a) * z a := by
    simp [complexExpect, map_sub, sub_mul, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ a ∈ s, ‖fourierCast (p a - q a) * z a‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ s, ((|p a - q a| : ℚ) : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [norm_mul, norm_fourierCast]
      have hh := mul_le_mul_of_nonneg_left (hz a ha)
        (show (0 : ℝ) ≤ ((|p a - q a| : ℚ) : ℝ) by positivity)
      simpa only [mul_one] using hh
    _ = _ := by
      unfold totalVariation
      push_cast
      ring

end Erdos156MomentDeficit

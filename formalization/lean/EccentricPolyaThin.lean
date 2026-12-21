import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform cutoff for an eccentric ring, conditional on explicit spectral inputs.
h = 1-r, x = frequency, y^11 = x. A cell records its scaled outer length W,
its normalized area contribution V and four times its strict count M.
The merge constructor is arithmetic only. The spectral gluing bound occurs
separately in Inputs. -/
namespace EccentricPolya.Thin
set_option maxHeartbeats 2000000

inductive Partition (h x c B : ℝ) : ℝ → ℝ → ℝ → Prop where
  | keep {W V M : ℝ} (hw : 0 ≤ W) (size : V ≤ 8*h*x*W)
      (gain : V+c*W ≤ M+B*h^2*V) : Partition h x c B W V M
  | skip {W V : ℝ} (hv : 0 ≤ V) (tiny : 512*V ≤ c*W) :
      Partition h x c B W V 0
  | join {W V M W' V' M' : ℝ} (a : Partition h x c B W V M)
      (b : Partition h x c B W' V' M') :
      Partition h x c B (W+W') (V+V') (M+M')

variable {h x c B W V M : ℝ}

/-- One affine inequality pays for every skipped cell, including an arbitrary
number of cells near a narrow gap. -/
theorem charge (p : Partition h x c B W V M) (hx : 1 ≤ 8*h*x)
    (hc : 0 < c) (hc' : c ≤ 1) (hb : 0 ≤ B) :
    c*V ≤ 8*h*x*(M-V+B*h^2*V+c/256*W) := by
  induction p with
  | @keep W V M hw size gain =>
    have hh : 0 ≤ 8*h*x := by linarith
    linarith only [mul_le_mul_of_nonneg_left size hc.le,
      mul_le_mul_of_nonneg_left gain hh, mul_nonneg hh (mul_nonneg hc.le hw)]
  | @skip W V hv tiny =>
    have hv' := mul_le_mul_of_nonneg_right hc' hv
    have pos : 0 ≤ B*h^2*V := by positivity
    have cost : V ≤ 0-V+B*h^2*V+c/256*W := by linarith only [tiny,pos]
    have mul := mul_le_mul_of_nonneg_right hx (hv.trans cost)
    linarith only [hv',cost,mul]
  | join _ _ ih jh => linarith only [ih,jh]

def volume (h x : ℝ) := h*(2-h)*x^2

theorem thinBarrier (p : Partition h x c B W (volume h x) M)
    (hx : 1 ≤ 8*h*x) (hl : W ≤ 8*x) (hx0 : 0 < x)
    (hh : 0 < h) (hh' : h ≤ 1) (hc : 0 < c) (hc' : c ≤ 1) (hb : 0 ≤ B)
    (bad : M ≤ volume h x) : c ≤ 32*B*h^3*x := by
  have hp := charge p hx hc hc' hb
  have lo : h*x^2 ≤ volume h x := by
    unfold volume
    linarith only [mul_nonneg (mul_nonneg hh.le (sub_nonneg.mpr hh')) (sq_nonneg x)]
  have hi : volume h x ≤ 2*h*x^2 := by
    unfold volume
    linarith only [mul_nonneg (sq_nonneg h) (sq_nonneg x)]
  apply le_of_mul_le_mul_left _ (show 0 < h*x^2 by positivity)
  have h1 := mul_le_mul_of_nonneg_left bad (show 0 ≤ 8*h*x by positivity)
  have h2 := mul_le_mul_of_nonneg_left hi (show 0 ≤ 8*h*x*B*h^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 8*h*x*c by positivity)
  linarith only [hp,mul_le_mul_of_nonneg_left lo hc.le,h1,h2,h3,
    show 0 ≤ c*h*x^2 by positivity]

/-- Four times the exterior count at its kth frequency is at most 4k.
No spectral assertion is built into the definition of partition. -/
structure Inputs (h y k C c B h₀ : ℝ) : Prop where
  gap : 0 < h
  gap_le : h ≤ 1
  root : 0 ≤ y
  index : 1 ≤ k
  disk : 1 ≤ y → volume h (y^11) + 2*h*y^11 ≤ 4*k+2*C*y^7
  angular : h ≤ h₀ → y^11/4-1 ≤ k
  cells : h ≤ h₀ → 1 ≤ 8*h*y^11 → ∃ W M, W ≤ 8*y^11 ∧ M ≤ 4*k ∧
    Partition h (y^11) c B W (volume h (y^11)) M

variable {y k C h₀ Y : ℝ}

theorem rootCutoff (a : Inputs h y k C c B h₀)
    (hc : 0 < c) (hc' : c ≤ 1) (hb : 0 ≤ B) (h₀p : 0 < h₀)
    (hy : 1 ≤ Y) (far : C < h₀*Y) (near : 32*B*C^3 < c*Y)
    (bad : 4*k ≤ volume h (y^11)) : y < Y := by
  apply lt_of_not_ge
  intro hY
  have hy1 := hy.trans hY
  have hyp : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hh := a.gap
  have scale : h*y^4 ≤ C := by
    apply le_of_mul_le_mul_left _ (show 0 < y^7 by positivity)
    linarith only [a.disk hy1,bad]
  have hthin : h ≤ h₀ := by
    have hy4 : y ≤ y^4 := by
      have h3 : 1 ≤ y^3 := one_le_pow₀ hy1
      linarith only [mul_le_mul_of_nonneg_left h3 hyp.le]
    apply le_of_mul_le_mul_right _ hyp
    linarith only [scale,far,mul_le_mul_of_nonneg_left hy4 hh.le,
      mul_le_mul_of_nonneg_left hY h₀p.le]
  have hfreq : 1 ≤ 8*h*y^11 := by
    have hhigh : 4*k ≤ 2*h*(y^11)^2 := by
      unfold volume at bad
      linarith only [bad,mul_nonneg (sq_nonneg h) (sq_nonneg (y^11))]
    have ha := a.angular hthin
    have hx : 0 < y^11 := by positivity
    apply le_of_mul_le_mul_right _ hx
    linarith only [hhigh,ha,a.index]
  obtain ⟨W,M,hl,hm,hp⟩ := a.cells hthin hfreq
  have hbar := thinBarrier hp hfreq hl (by positivity) hh a.gap_le hc hc' hb (hm.trans bad)
  have cube := pow_le_pow_left₀ (show 0 ≤ h*y^4 by positivity) scale 3
  linarith only [near,mul_le_mul_of_nonneg_left cube hb,
    mul_le_mul_of_nonneg_right hbar hyp.le,mul_le_mul_of_nonneg_left hY hc.le]

/-- A violation forces both a bounded index and a positive minimum thickness,
with no bound on relative eccentricity. -/
theorem violationBox (a : Inputs h y k C c B h₀)
    (hc : 0 < c) (hc' : c ≤ 1) (hb : 0 ≤ B) (h₀p : 0 < h₀)
    (hy : 1 ≤ Y) (far : C < h₀*Y) (near : 32*B*C^3 < c*Y)
    (bad : 4*k ≤ volume h (y^11)) :
    y < Y ∧ 4*k < Y^22 ∧ 2 < h*Y^22 := by
  have hs := rootCutoff a hc hc' hb h₀p hy far near bad
  have hw := pow_lt_pow_left₀ hs a.root (show (22 : ℕ) ≠ 0 by decide)
  have hh := a.gap
  unfold volume at bad
  refine ⟨hs,?_,?_⟩
  · linarith only [bad,hw,mul_nonneg (sq_nonneg (1-h)) (sq_nonneg (y^11))]
  · linarith only [bad,a.index,mul_lt_mul_of_pos_left hw hh,
      mul_nonneg (sq_nonneg h) (sq_nonneg (y^11))]


/-- The conformal strip does not lose its relative derivative bound when
the Möbius parameter approaches one. No lower bound on 1-a is used. -/
theorem conformalGap {a s : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hs : 0 < s) (hs' : s < 1) (hh : 0 < h)
    (identity : (1-s)*(1+a^2*s) = h*(1-a^2*s^2)) :
    (1-2*h)*(1-s) ≤ 2*h*(1-a) := by
  have h1 := sub_pos.mpr ha'
  have h2 := sub_pos.mpr hs'
  have upper : 1-a^2*s^2 ≤ 2*((1-a)+(1-s)) := by
    linarith only [sq_nonneg (1-a*s),mul_nonneg h1.le h2.le]
  have cost : 0 ≤ (1-s)*a^2*s := by positivity
  linarith only [identity,cost,mul_le_mul_of_nonneg_left upper hh.le]

/-- The same cutoff works simultaneously for all signed displacements and
all radii. The analytic bridge must realize y^22 as the actual eigenvalue. -/
theorem uniformRegime (μ : ℝ → ℝ → ℕ → ℝ)
    (hc : 0 < c) (hc' : c ≤ 1) (hb : 0 ≤ B) (h₀p : 0 < h₀)
    (hy : 1 ≤ Y) (far : C < h₀*Y) (near : 32*B*C^3 < c*Y)
    (bridge : ∀ r d : ℝ, 0 < r → r < 1 → |d| < 1-r →
      ∀ k : ℕ, 0 < k → ∃ y : ℝ,
        μ r d k = y^22 ∧ Inputs (1-r) y (k : ℝ) C c B h₀) :
    ∀ r d : ℝ, 0 < r → r < 1 → |d| < 1-r →
      ∀ k : ℕ, 0 < k → (Y^22 ≤ 4*(k : ℝ) ∨ (1-r)*Y^22 ≤ 2) →
        (1-r^2)*μ r d k < 4*(k : ℝ) := by
  intro r d hr hr' hd k hk region
  obtain ⟨y,heq,hi⟩ := bridge r d hr hr' hd k hk
  rw [heq]
  apply lt_of_not_ge
  intro bad
  have hbad : 4*(k : ℝ) ≤ volume (1-r) (y^11) := by
    unfold volume
    linarith only [bad]
  obtain ⟨_,hindex,hgap⟩ := violationBox hi hc hc' hb h₀p hy far near hbad
  exact region.elim (not_le_of_gt hindex) (not_le_of_gt hgap)

end EccentricPolya.Thin
#print axioms EccentricPolya.Thin.charge
#print axioms EccentricPolya.Thin.thinBarrier
#print axioms EccentricPolya.Thin.rootCutoff
#print axioms EccentricPolya.Thin.violationBox
#print axioms EccentricPolya.Thin.conformalGap
#print axioms EccentricPolya.Thin.uniformRegime

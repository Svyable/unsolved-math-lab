import EccentricPolyaVariational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

variable {d r x : ℝ}

/-- The comparison uses only a dimensionless angular distance. -/
theorem arcDen {a k θ : ℝ} (_ha : 0 ≤ a) (lt : a < 1) (kn : 0 ≤ k) (ka : k ≤ a)
    (near : 1-k ≤ (1-a)*(1+a/2)) (angle : |θ-π| ≤ 1-a) :
    den k θ ≤ 13/8*(1+a)*(1-a)^2 := by
  have co : 1+cos θ ≤ (1-a)^2/2 := by
    have h := one_sub_sq_div_two_le_cos (x:=θ-π)
    rw [cos_sub_pi] at h
    have j := pow_le_pow_left₀ (abs_nonneg _) angle 2
    rw [sq_abs] at j
    linarith
  have coeff : (1+a/2)^2+a ≤ 13/8*(1+a) := by nlinarith
  have v := pow_le_pow_left₀ (show 0 ≤ 1-k by linarith) near 2
  unfold den
  linarith only [v,mul_le_mul_of_nonneg_left co kn,
    mul_le_mul_of_nonneg_right ka (sq_nonneg (1-a)),
    mul_le_mul_of_nonneg_right coeff (sq_nonneg (1-a))]

namespace Coordinates
variable (c : Coordinates d r)

theorem radialLower (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : r ≤ radius c.H t := by
  let u := radius c.H 0
  have g : Chart c.a c.H 1 := ⟨c.ha,c.lt,c.hp,one_pos⟩
  obtain ⟨up,ul,kl⟩ := radial g (left_mem_Icc.mpr zero_le_one)
  have kn := mul_nonneg c.ha up.le
  have denom : 0 < 1-(c.a*u)^2 := by
    unfold u; nlinarith
  have le : u ≤ radius c.H t := by
    apply exp_le_exp.mpr
    linarith only [mul_nonneg c.hp.le ht.1]
  apply le_trans _ le
  have eq := c.id
  unfold imageRadius at eq
  rw [← eq,div_le_iff₀ denom]
  have h : (c.a*u)^2 ≤ c.a^2 := pow_le_pow_left₀ kn (mul_le_of_le_one_right c.ha ul) _
  change (1-c.a^2)*u ≤ u*(1-(c.a*u)^2)
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ u from up.le)]

def arcStart := (π-(1-c.a))/c.H
def arcLength := 2*(1-c.a)/c.H
def floorSpeed (x : ℝ) := (7/13)*x*c.H/(1-c.a)

theorem arcWindow : 0 < c.arcStart ∧ 0 < c.arcLength ∧ c.arcStart+c.arcLength < c.T := by
  have hp := c.hp
  have ap := sub_pos.mpr c.lt
  unfold arcStart arcLength
  refine ⟨div_pos (by linarith [two_le_pi,c.ha]) hp,by positivity,?_⟩
  rw [← add_div,div_lt_iff₀ hp]
  linarith [c.wrap,c.ha,two_le_pi]

theorem floorPos (xp : 0 < x) : 0 < c.floorSpeed x :=
  div_pos (mul_pos (by positivity) c.hp) (sub_pos.mpr c.lt)

theorem wideArc (thin : 1-r ≤ 1/8) (xp : 0 < x)
    (y : ℝ) (hy : y ∈ Icc c.arcStart (c.arcStart+c.arcLength))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    c.floorSpeed x ^ 2 ≤ weight c.a c.H x y t := by
  let a := c.a
  let u := radius c.H t
  let k := a*u
  have g : Chart c.a c.H x := ⟨c.ha,c.lt,c.hp,xp⟩
  obtain ⟨up,ul,kl⟩ := radial g ht
  have an : 0 ≤ a := c.ha
  have ap : 0 < 1-a := sub_pos.mpr c.lt
  have hp := c.hp
  have kn : 0 ≤ k := mul_nonneg an up.le
  have ka : k ≤ a := mul_le_of_le_one_right an ul
  have step : c.H ≤ (1-a)/2 := by
    exact (c.gap thin).trans (by
      change 4*(1-r)*(1-a) ≤ _
      linarith only [mul_le_mul_of_nonneg_right thin ap.le])
  have near : 1-k ≤ (1-a)*(1+a/2) := by
    have e : 1-c.H ≤ u := by
      unfold u radius
      linarith only [add_one_le_exp (c.H*(t-1)),mul_nonneg hp.le ht.1]
    unfold k
    linarith only [mul_le_mul_of_nonneg_left (show 1-(1-a)/2 ≤ u by linarith) an]
  have angle : |c.H*y-π| ≤ 1-a := by
    obtain ⟨l,h⟩ := hy
    unfold arcStart at l h
    unfold arcLength at h
    rw [← add_div] at h
    unfold a
    rw [abs_le]
    constructor <;> linarith only [(div_le_iff₀ hp).mp l,(le_div_iff₀ hp).mp h]
  have d := arcDen an c.lt kn ka near angle
  have u0 : 7/8 ≤ u := by linarith [c.radialLower t ht]
  have j : 0 < 1-a^2 := by nlinarith
  apply pow_le_pow_left₀ (c.floorPos xp).le _ 2
  rw [speedEq g y ht]
  change (7/13)*x*c.H/(1-a) ≤ x*c.H*((1-a^2)*u)/den k (c.H*y)
  rw [div_le_div_iff₀ ap (denPos kn kl _)]
  linarith only [mul_le_mul_of_nonneg_left d (mul_pos xp hp).le,
    mul_le_mul_of_nonneg_left u0 (show 0 ≤ x*c.H*(1-a^2)*(1-a) by positivity)]

end Coordinates
end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.Coordinates.wideArc

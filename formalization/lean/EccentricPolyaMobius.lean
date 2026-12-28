import EccentricPolyaThin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace EccentricPolya.Thin
open Set Real
set_option maxHeartbeats 1000000

/-- Cleared inequalities for the inverse disk automorphism, with no clearance floor. -/
theorem annulus {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (inside : d+r < 1) :
    ∃ a s : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 < s ∧ s < 1 ∧
    (1-s)*(1+a^2*s) = (1-r)*(1-a^2*s^2) ∧
    ∀ x y : ℝ, x^2+y^2 < 1 →
      let D := (1-a*x)^2+a^2*y^2
      let N := (x-a)^2+y^2
      0 < D ∧ N < D ∧ (s^2*D < N ↔ r^2 < (x-d)^2+y^2) := by
  let f := fun a : ℝ => (d-a)*(1-a*d)+a*r^2
  have left : 0 ≤ f 0 := by simpa [f] using hd
  have right : f 1 < 0 := by
    unfold f
    nlinarith [mul_pos (show 0 < 1-d-r by linarith) (show 0 < 1-d+r by linarith)]
  obtain ⟨a,ha,root⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    (show ContinuousOn f (Icc 0 1) by unfold f; fun_prop)
    (show (0:ℝ) ∈ Icc (f 1) (f 0) from ⟨right.le,left⟩)
  have lt : a < 1 := ha.2.lt_of_ne (fun e => by rw [e] at root; linarith)
  have den : r < 1-a*d := by nlinarith
  have dp : 0 < 1-a*d := hr.trans den
  let s := r/(1-a*d)
  have sp : 0 < s := div_pos hr dp
  have sl : s < 1 := (div_lt_one dp).mpr den
  have sr : s*(1-a*d) = r := div_mul_cancel₀ _ dp.ne'
  have center : d-a = -(a*r*s) := by
    apply mul_right_cancel₀ dp.ne'
    unfold f at root
    linear_combination root + a*r*sr
  refine ⟨a,s,ha.1,lt,sp,sl,?_,?_⟩
  · linear_combination -sr - a*s*center
  intro x y xy
  dsimp only
  have lt2 : a^2 < 1 := by nlinarith [ha.1]
  have outer : (x-a)^2+y^2 < (1-a*x)^2+a^2*y^2 := by
    linarith only [mul_pos (sub_pos.mpr lt2) (sub_pos.mpr xy)]
  have ps : 0 < 1-a^2*s^2 := by
    nlinarith [mul_lt_mul_of_pos_right lt2 (show 0 < s^2 by positivity)]
  refine ⟨by nlinarith [sq_nonneg (x-a)],outer,?_⟩
  have e : (x-a)^2+y^2 - s^2*((1-a*x)^2+a^2*y^2) =
      (1-a^2*s^2)*((x-d)^2+y^2-r^2) := by
    have u : x-a = (x-d)-a*r*s := by linarith
    have v : s*(1-a*x) = r-a*s*(x-d) := by linarith
    rw [u, mul_add, ← mul_pow, v]
    ring
  rw [← sub_pos, e, mul_pos_iff_of_pos_left ps, sub_pos]

/-- Explicit scaled strip height, even for a approaching one. -/
theorem stripHeight {a s h : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hs : 0 < s) (hs' : s < 1) (hh : 0 < h) (thin : h ≤ 1/8)
    (id : (1-s)*(1+a^2*s) = h*(1-a^2*s^2)) :
    -Real.log s ≤ 4*h*(1-a) := by
  have gap := conformalGap ha ha' hs hs' hh id
  have small : 1-s ≤ h := by
    linarith only [id, mul_nonneg (sub_nonneg.mpr hs'.le) (show 0 ≤ a^2*s by positivity),
      show 0 ≤ h*a^2*s^2 by positivity]
  have bound : 3*(1-s) ≤ 8*h*(1-a) := by
    linarith only [gap,mul_nonneg (show 0 ≤ 1-8*h by linarith) (sub_nonneg.mpr hs'.le)]
  have l := Real.one_sub_inv_le_log_of_pos hs
  have t := mul_le_mul_of_nonneg_left l hs.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hs.ne'] at t
  apply le_of_mul_le_mul_left _ hs
  linarith only [t,bound,mul_nonneg (show 0 ≤ 3*s-2 by linarith)
    (mul_nonneg hh.le (sub_nonneg.mpr ha'.le))]

end EccentricPolya.Thin
#print axioms EccentricPolya.Thin.annulus
#print axioms EccentricPolya.Thin.stripHeight

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Effective bounds on any fixed radius band. The disk phase estimate,
bracketing at the strict count and the angular min-max step are external.
y³ is the eigenfrequency, k the zero-based index, h = 1-r. -/
namespace EccentricPolya.Effective
set_option maxHeartbeats 2000000
variable {r y k η : ℝ}

/-- The scalar comparison for a ray about the center of the hole.
s is its outer radius, t the conjugate radius, L = log(s/r).
The model weight is (s-r)(t+r). -/
theorem rayWeights {s t L : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hs : r ≤ s) (ht : r ≤ t) (ht' : t ≤ 2-r)
    (logBound : r*L ≤ s-r) :
    r*((s-r)*(t+r)) ≤ s^2-r^2 ∧
    2*r^2*L ≤ (s-r)*(t+r) := by
  have hn := sub_nonneg.mpr hs
  constructor
  · have hp : 0 ≤ s+r-r*(t+r) := by
      linarith only [hs,mul_le_mul_of_nonneg_left ht' hr.le]
    linarith only [mul_nonneg hn hp]
  · linarith only [mul_le_mul_of_nonneg_left logBound hr.le,
      mul_le_mul_of_nonneg_left ht hn]

/-- Bound from two disk errors of at most 256 y² each, with y³ ≥ 1.
D counts strict unit-disk frequencies. -/
theorem diskCap (D : ℝ → ℕ) (hr : 0 < r) (hr' : r < 1)
    (hy : 1 ≤ y) (cut : (D (y^3) : ℝ) ≤ k + (D (r*y^3) : ℝ))
    (outer : (y^3)^2 + 2*y^3 ≤ 4*(D (y^3) : ℝ) + 256*y^2)
    (inner : 4*(D (r*y^3) : ℝ) ≤ (r*y^3)^2 + 2*r*y^3 + 256*y^2)
    (bad : 4*k ≤ (1-r^2)*(y^3)^2) :
    k*(1-r)^5 ≤ 140737488355328 := by
  have h := sub_pos.mpr hr'
  have yp := lt_of_lt_of_le zero_lt_one hy
  have scale : (1-r)*y ≤ 256 := by
    apply le_of_mul_le_mul_right _ (show 0 < y^2 by positivity)
    linarith only [bad,cut,outer,inner]
  have pow := pow_le_pow_left₀ (show 0 ≤ (1-r)*y by positivity) scale 6
  have upper : 4*k ≤ 2*(1-r)*(y^3)^2 := by
    linarith only [bad,mul_nonneg (sq_nonneg (1-r)) (sq_nonneg (y^3))]
  linarith only [pow,mul_le_mul_of_nonneg_right upper
    (show 0 ≤ (1-r)^5 by positivity)]

/-- A violation must survive a trigonometric trial space of degree n
where 2n ≤ k+1. -/
theorem angularBarrier {n : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hk : 7 ≤ k) (hn : 0 ≤ n) (ceil : 2*n ≤ k+1)
    (trial : r^3*(y^3)^2 ≤ n*(n+1))
    (bad : 4*k ≤ (1-r^2)*(y^3)^2) :
    4*r^3 < k*(1-r) := by
  have h := sub_pos.mpr hr'
  have hd : 4*n*(n+1) ≤ (k+1)*(k+3) := by
    linarith only [mul_nonneg (sub_nonneg.mpr ceil)
      (show 0 ≤ k+3+2*n by linarith)]
  have hp : (k+1)*(k+3) < 2*k^2 := by
    nlinarith [sq_nonneg (k-7)]
  have ha : 0 ≤ 1-r^2 := by nlinarith
  have hb := mul_le_mul_of_nonneg_left bad (show 0 ≤ r^3 by positivity)
  have ht := mul_le_mul_of_nonneg_left trial ha
  have hq : 0 < k := by linarith
  apply lt_of_mul_lt_mul_left _ hq.le
  have hu := mul_lt_mul_of_pos_left (hd.trans_lt hp) h
  linarith only [hb,ht,hu,mul_nonneg (sq_nonneg (1-r)) (sq_nonneg (y^3)),
    mul_nonneg (sq_nonneg (1-r)) (show 0 ≤ n*(n+1) by positivity)]

theorem bandCutoff (D : ℝ → ℕ) (hr : 0 < r) (hr' : r < 1)
    (hη : 0 < η) (band : η ≤ 1-r) (hk : 7 ≤ k) (hy : 1 ≤ y)
    (cut : (D (y^3) : ℝ) ≤ k + (D (r*y^3) : ℝ))
    (outer : (y^3)^2 + 2*y^3 ≤ 4*(D (y^3) : ℝ) + 256*y^2)
    (inner : 4*(D (r*y^3) : ℝ) ≤ (r*y^3)^2 + 2*r*y^3 + 256*y^2)
    (high : 140737488355328 < k*η^5) :
    (1-r^2)*(y^3)^2 < 4*k := by
  apply lt_of_not_ge
  intro bad
  have cap := diskCap D hr hr' hy cut outer inner bad
  exact (not_le_of_gt high) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hη.le band 5) (show 0 ≤ k by linarith)).trans cap)

end EccentricPolya.Effective
#print axioms EccentricPolya.Effective.rayWeights
#print axioms EccentricPolya.Effective.diskCap
#print axioms EccentricPolya.Effective.angularBarrier
#print axioms EccentricPolya.Effective.bandCutoff

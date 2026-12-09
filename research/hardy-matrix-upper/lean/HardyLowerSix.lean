module

public import Mathlib

@[expose] public section
namespace HardyLowerSix

noncomputable def Q (u v : ℝ) : ℝ :=
  (u ^ 2 + (7 / 250) * v ^ 2) ^ 2 + 2 * u ^ 4 + (2 / 5) * (7 / 250) ^ 2 * v ^ 4

theorem quartic_mono {u v u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ u') (hv' : v ≤ v') : Q u v ≤ Q u' v' := by
  have h2u : u ^ 2 ≤ u' ^ 2 := pow_le_pow_left₀ hu hu' _
  have h2v : v ^ 2 ≤ v' ^ 2 := pow_le_pow_left₀ hv hv' _
  have hj : 0 ≤ u ^ 2 + (7 / 250) * v ^ 2 := by positivity
  have hm : u ^ 2 + (7 / 250) * v ^ 2 ≤ u' ^ 2 + (7 / 250) * v' ^ 2 := by linarith
  have h4u : u ^ 4 ≤ u' ^ 4 := pow_le_pow_left₀ hu hu' _
  have h4v : v ^ 4 ≤ v' ^ 4 := pow_le_pow_left₀ hv hv' _
  have hh := pow_le_pow_left₀ hj hm 2
  unfold Q
  linarith

theorem rational_margin :
    (355 / 113 : ℝ) ^ 4 / 128 < Q (687518 / 1000000) (1745003 / 1000000) := by
  norm_num [Q]

theorem counterexample_arithmetic {u v p : ℝ}
    (hu : 687518 / 1000000 ≤ u) (hv : 1745003 / 1000000 ≤ v)
    (hp : 0 ≤ p) (hp' : p ≤ 355 / 113) : p ^ 4 / 128 < Q u v := by
  have h1 := pow_le_pow_left₀ hp hp' 4
  have h2 := quartic_mono (by norm_num : (0 : ℝ) ≤ 687518 / 1000000)
    (by norm_num : (0 : ℝ) ≤ 1745003 / 1000000) hu hv
  linarith [rational_margin]

theorem panel_mean (j h : ℝ) :
    ((((j + 1) * h) ^ 2 + ((j + 1) * h) * (j * h) + (j * h) ^ 2) / 3) =
      (3 * j ^ 2 + 3 * j + 1) * h ^ 2 / 3 := by ring

#print axioms quartic_mono
#print axioms rational_margin
#print axioms counterexample_arithmetic
#print axioms panel_mean

end HardyLowerSix

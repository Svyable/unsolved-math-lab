module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Candidate finite rational core of the signed-triple moment obstruction

This is only the terminal rational contradiction. The separate finite-moment
and coverage modules supply other dependencies. Exact-head CI is the certifier.
-/

namespace Erdos156MomentDeficit

def lowerVariance : ℚ := 1/12 - 1/120000 - 3/2000

def upperFourth : ℚ :=
  1/80 + (1/2) * (3/2000)^2 + (3/2000)^4 + 6/2000

theorem rationalMomentGap :
    3 * upperFourth < 7 * lowerVariance ^ 2 := by
  norm_num [upperFourth, lowerVariance]

theorem rationalMomentSeparation (v k : ℚ)
    (hv : lowerVariance ≤ v) (hk : k ≤ upperFourth)
    (hm : 7 * v ^ 2 ≤ 3 * k) : False := by
  have hL : 0 ≤ lowerVariance := by norm_num [lowerVariance]
  have hmul : 0 ≤ (v - lowerVariance) * (v + lowerVariance) :=
    mul_nonneg (sub_nonneg.mpr hv) (by linarith)
  have hsq : lowerVariance ^ 2 ≤ v ^ 2 := by nlinarith [hmul]
  have hgap := rationalMomentGap
  linarith only [hsq, hk, hm, hgap]

#print axioms rationalMomentGap
#print axioms rationalMomentSeparation

end Erdos156MomentDeficit

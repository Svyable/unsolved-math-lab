import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace Erdos650.WeightedMulticut

-- Candidate finite arithmetic core; the Hall transport is separate.
theorem pair_sum_ge {a b q r : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 1 ≤ r) (hp : q ≤ a*b) (hgap : (r-1)^2 < 4*q) :
    r ≤ a+b := by
  by_contra! h
  have hle : a+b ≤ r-1 := by omega
  have hmul := mul_nonneg (show 0 ≤ r-1-(a+b) by omega)
    (show 0 ≤ r-1+(a+b) by omega)
  nlinarith [sq_nonneg (a-b)]

theorem eighteen_cut (a b c d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h1 : 18 ≤ a*b) (h2 : 17 ≤ c*d) :
    18 ≤ a+b+c+d := by
  have h₁ := pair_sum_ge (r := 9) ha hb (by norm_num) h1 (by norm_num)
  have h₂ := pair_sum_ge (r := 9) hc hd (by norm_num) h2 (by norm_num)
  omega

theorem occupancy_wall : ∃ a b c d : ℤ,
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    19 ≤ a*b ∧ 19 ≤ b*c ∧ 18 ≤ c*d ∧ a+b+c+d < 19 := by
  exact ⟨4,5,4,5, by norm_num⟩

#print axioms pair_sum_ge
#print axioms eighteen_cut
#print axioms occupancy_wall

end Erdos650.WeightedMulticut

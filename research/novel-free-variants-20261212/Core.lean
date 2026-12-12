import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace NovelFreeVariants

theorem two_cut_rank_budget (l m r s jump diag : ℤ)
    (hdiag : diag ≤ l * r) (hcount : s ≤ diag + jump)
    (hbudget : 2 * jump ≤ (l + r) * m * (m - 1) - 2 * (m - 1) * s) :
    2 * m * s ≤ 2 * l * r + (l + r) * m * (m - 1) := by
  nlinarith only [hdiag, hcount, hbudget]

theorem balanced_rank_defect (l m s d : ℤ)
    (hslots : s + d = l * m) (hpay : s ≤ l * l + (m - 1) * d) :
    m * d ≥ l * (m - l) := by
  nlinarith only [hslots, hpay]

theorem no_small_multiple (p d : ℤ) (hp : 0 < p)
    (hlo : -p < d) (hhi : d < p) (h : p ∣ d) : d = 0 := by
  rcases h with ⟨z, hz⟩
  rcases lt_trichotomy z 0 with hn | he | hpz
  · have hh : 0 ≤ -1 - z := by omega
    have hm : 0 ≤ p * (-1 - z) := mul_nonneg (le_of_lt hp) hh
    nlinarith only [hz, hlo, hm]
  · simpa [he] using hz
  · have hh : 0 ≤ z - 1 := by omega
    have hm : 0 ≤ p * (z - 1) := mul_nonneg (le_of_lt hp) hh
    nlinarith only [hz, hhi, hm]

theorem quadratic_collision_identity (a b N k r t : ℤ)
    (h : 2*a*(r^2-t^2-k*N) = a*k^2+b*k) :
    (a*N^2+b*N) + (a*(N+2*r+k)^2+b*(N+2*r+k)) =
    (a*(N+r+k-t)^2+b*(N+r+k-t)) + (a*(N+r+k+t)^2+b*(N+r+k+t)) := by
  linear_combination h

theorem three_cube_collision_identity (N t : ℤ)
    (h : 126*N = 36*t^3-60*t^2-540*t+60) :
    (N+1)^3 + (N+4*t-5)^3 + (N+5*t+4)^3 =
    (N+t)^3 + (N+2*t)^3 + (N+6*t)^3 := by
  linear_combination h

#print axioms two_cut_rank_budget
#print axioms balanced_rank_defect
#print axioms no_small_multiple
#print axioms quadratic_collision_identity
#print axioms three_cube_collision_identity

end NovelFreeVariants

import EccentricPolyaArcTrials
import EccentricPolyaConstant
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

variable {d r x : ℝ}

theorem lowSurplus (hr : 0 < r) (inside : |d| < 1-r)
    (thin : 1-r ≤ 1/8) (xp : 0 < x) (low : (1-r)*x ≤ 1/4) :
    Nonempty (Coordinates d r) ∧ ∀ c : Coordinates d r,
      ∃ n : ℕ, c.TrialDimension x n ∧ (n:ℕ∞) ≤ c.neumannIndex x ∧
        (1-r^2)*x^2+x/26 ≤ 4*(n:ℝ) := by
  refine ⟨coordinates hr inside,?_⟩
  intro c
  have size : (1-r^2)*x^2 ≤ x/2 := by
    linarith only [mul_le_mul_of_nonneg_right low xp.le,sq_nonneg ((1-r)*x)]
  obtain ⟨n,h,b⟩ := c.angularTrials thin xp
  have best : ∃ j : ℕ, c.Negative x j ∧ 7*x/13 ≤ 4*(j:ℝ) := by
    have bound := mul_le_mul_of_nonneg_right pi_le_four
      (show 0 ≤ (n:ℝ)+1 by positivity)
    rcases le_total (n:ℝ) 1 with small|large
    · exact ⟨1,c.constantMode xp,by push_cast; linarith only [small,b,bound]⟩
    exact ⟨n,h,by linarith only [large,b,bound]⟩
  obtain ⟨j,nj,ej⟩ := best
  have tr := c.injectTrials nj
  exact ⟨j,tr,le_iSup_of_le j (le_iSup_of_le tr le_rfl),by linarith only [size,ej]⟩

/-- Uniform from arbitrarily small positive frequency through the
cubic cutoff. The first disjunct also works on much thicker rings. -/
theorem fullWindow (hr : 0 < r) (inside : |d| < 1-r) (xp : 0 < x)
    (range : (1-r ≤ 1/8 ∧ (1-r)*x ≤ 1/4) ∨
      (1-r ≤ 1/1100000000 ∧ 43333222400*(1-r)^3*x ≤ 1)) :
    Nonempty (Coordinates d r) ∧ ∀ c : Coordinates d r,
      ∃ n : ℕ, c.TrialDimension x n ∧ (n:ℕ∞) ≤ c.neumannIndex x ∧
        (1-r^2)*x^2+x/512 ≤ 4*(n:ℝ) := by
  by_cases low : (1-r)*x ≤ 1/4
  · have thin : 1-r ≤ 1/8 := by rcases range with h|h <;> linarith [h.1]
    obtain ⟨ex,hit⟩ := lowSurplus hr inside thin xp low
    refine ⟨ex,?_⟩
    intro c
    obtain ⟨n,tr,le,b⟩ := hit c
    exact ⟨n,tr,le,by linarith only [b,xp]⟩
  obtain ⟨thin,upper⟩ := range.resolve_left (fun h => low h.2)
  obtain ⟨ex,hit⟩ := optimizedRing hr inside thin (by linarith) (by linarith only [upper])
  refine ⟨ex,?_⟩
  intro c
  obtain ⟨n,h,_,b⟩ := hit c
  have tr := c.injectTrials h
  exact ⟨n,tr,le_iSup_of_le n (le_iSup_of_le tr le_rfl),b⟩

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.lowSurplus
#print axioms EccentricPolya.Ring.fullWindow

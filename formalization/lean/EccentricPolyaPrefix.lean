import EccentricPolyaLevels
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

variable {d r : ℝ} {k : ℕ}

/-- Two explicit index ranges, uniform over the entire open offset interval. -/
theorem polyaPrefix (hr : 0 < r) (inside : |d| < 1-r) (kp : 1 ≤ k)
    (range : (1-r ≤ 1/8 ∧ 64*(k:ℝ)*(1-r) ≤ 1+r) ∨
      (1-r ≤ 1/1100000000 ∧ 4*(k:ℝ)*43333222400^2*(1-r)^5 ≤ 1+r)) :
    Nonempty (Coordinates d r) ∧ ∀ c : Coordinates d r,
      (1-r^2)*c.mu k < 4*k := by
  have hp := (abs_nonneg d).trans_lt inside
  have ap : 0 < 1-r^2 := by nlinarith
  let x := √(4*(k:ℝ)/(1-r^2))
  have xp : 0 < x := by unfold x; positivity
  have bar : (1-r^2)*x^2 = 4*(k:ℝ) := by
    unfold x
    rw [sq_sqrt (by positivity),mul_div_cancel₀ _ ap.ne']
  have cut : (1-r ≤ 1/8 ∧ (1-r)*x ≤ 1/4) ∨
      (1-r ≤ 1/1100000000 ∧ 43333222400*(1-r)^3*x ≤ 1) := by
    rcases range with g|g
    · refine Or.inl ⟨g.1,?_⟩
      apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 1/4)
      apply le_of_mul_le_mul_left _ (show 0 < 1+r by positivity)
      have e := congrArg (fun v : ℝ => v*(1-r)) bar
      linarith only [g.2,e]
    · refine Or.inr ⟨g.1,?_⟩
      apply le_of_sq_le_sq _ zero_le_one
      apply le_of_mul_le_mul_left _ (show 0 < 1+r by positivity)
      have z := g.2
      rw [← bar] at z
      linarith only [z]
  obtain ⟨ex,h⟩ := belowBarrier hr inside kp xp bar cut
  exact ⟨ex,fun c => (h c).2.2⟩

theorem uniformPrefix (hr : 0 < r) (inside : |d| < 1-r)
    (thin : 1-r ≤ 1/1100000000) (kp : 1 ≤ k) (cap : k ≤ 428836219112345931207013) :
    Nonempty (Coordinates d r) ∧ ∀ c : Coordinates d r,
      (1-r^2)*c.mu k < 4*k := by
  apply polyaPrefix hr inside kp
  refine Or.inr ⟨thin,?_⟩
  have hp := (abs_nonneg d).trans_lt inside
  have u : (k:ℝ) ≤ 428836219112345931207013 := by exact_mod_cast cap
  have s := pow_le_pow_left₀ hp.le thin 5
  have t := mul_le_mul u s (by positivity) (by positivity)
  linarith only [t,thin]

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.polyaPrefix
#print axioms EccentricPolya.Ring.uniformPrefix

import EccentricPolyaHeight
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 3200000
variable {d r x y C : ℝ} {k : ℕ}

theorem tightWindow (hr : 0 < r) (inside : |d| < 1-r)
    (thin : 1-r ≤ 1/332200000) (xp : 0 < x)
    (top : 380000000*(1-r)^3*x ≤ 1) (c : Coordinates d r) :
    ∃ n : ℕ, c.TrialDimension x n ∧ (1-r^2)*x^2+x/2048 ≤ 4*(n:ℝ) := by
  have p := (abs_nonneg d).trans_lt inside
  let b := 151/500*(1-r)
  by_cases freq : 1 ≤ 8*b*x
  · have g : Small c.a c.H x b :=
      ⟨⟨c.ha,c.lt,c.hp,xp⟩,by unfold b; positivity,by unfold b; linarith,
       by unfold b; linarith only [c.tightHeight p thin],freq⟩
    obtain ⟨n,w,z⟩ := globalSpace g c.tp c.wrap
    rw [c.id] at z
    refine ⟨n,c.injectTrials (c.transfer xp w),le_trans ?_ z⟩
    have e : 1/(32*b*x)*(x^2*(1-r^2)) = 500*x*(1+r)/(32*151) := by
      unfold b; field_simp; ring
    have err : cost*b^2*(x^2*(1-r^2)) ≤ 1626/10000*x := by
      unfold b cost
      linarith only [mul_le_mul_of_nonneg_right top xp.le,
        show 0 ≤ (1-r)^4*x^2 by positivity,xp]
    unfold factor
    linarith only [e,err,mul_le_mul_of_nonneg_left pi_le_four xp.le,
      mul_le_mul_of_nonneg_right thin xp.le,xp]
  by_cases low : (1-r)*x ≤ 1/4
  · obtain ⟨n,w,_,j⟩ := (lowSurplus hr inside (by linarith) xp low).2 c
    exact ⟨n,w,by linarith only [j,xp]⟩
  obtain ⟨n,w,j⟩ := c.angularTrials (by linarith) xp
  refine ⟨n,c.injectTrials w,?_⟩
  unfold b at freq
  linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge freq) xp.le,low,mul_le_mul_of_nonneg_right thin xp.le,j,
    mul_le_mul_of_nonneg_right pi_le_four (show 0 ≤ (n:ℝ)+1 by positivity),sq_nonneg ((1-r)*x)]

theorem tightBarrier (hr : 0 < r) (inside : |d| < 1-r) (kp : 1 ≤ k)
    (thin : 1-r ≤ 1/332200000) (xp : 0 < x)
    (bar : (1-r^2)*x^2 = 4*k) (top : 380000000*(1-r)^3*x ≤ 1)
    (c : Coordinates d r) : (1-r^2)*c.mu k < 4*k := by
  have p := (abs_nonneg d).trans_lt inside
  have ap : 0 < 1-r^2 := by nlinarith
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast kp
  have x1 : 1 ≤ x := by
    by_contra! h
    linarith only [bar,k1,pow_le_pow_left₀ xp.le h.le 2,sq_nonneg (r*x)]
  let t := x-1/8192
  have tp : 0 < t := by unfold t; linarith
  have tx : t < x := by unfold t; linarith
  obtain ⟨n,w,b⟩ := tightWindow hr inside thin tp
    ((mul_le_mul_of_nonneg_left tx.le (by positivity)).trans top) c
  have lt : k < n := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le tx.le 2) (sq_nonneg r)
    unfold t at *
    linarith only [bar,b,e,x1]
  have u : c.mu k ≤ t^2 := csInf_le (c.boundedLevels _) (c.inLevels tp w lt)
  rw [← bar]
  exact mul_lt_mul_of_pos_left (u.trans_lt (pow_lt_pow_left₀ tx tp.le (by decide))) ap

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.tightWindow
#print axioms EccentricPolya.Ring.tightBarrier

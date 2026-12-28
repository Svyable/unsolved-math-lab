import EccentricPolyaGridCut
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot Filter Topology
set_option maxHeartbeats 3200000
variable {m n : ℕ} {x a b : ℝ}

/-- In logarithmic radius the radial potential is exponential minus a constant. -/
def pot (x : ℝ) (m : ℕ) (t : ℝ) := (exp t*x)^2-(m:ℝ)^2
theorem potC (x : ℝ) (m : ℕ) : Continuous (pot x m) := by unfold pot; fun_prop

def drift (m : ℕ) (p : ℝ) := (p^2+(m:ℝ)^2)/(2*p^3)

theorem logScale (ab : a ≤ b) (pos : ∀ t ∈ Icc a b, 0 < pot x m t) :
    ∃ s : Scale, Fits s (pot x m) a b ∧
      ∀ t ∈ Icc a b, s.g t = s.p t * drift m (s.p t) := by
  obtain ⟨y,hy,lo⟩ := isCompact_Icc.exists_isMinOn ⟨a,left_mem_Icc.mpr ab⟩
    (potC x m).continuousOn
  let p t := √(max (pot x m y/2) (pot x m t))
  have pp t : 0 < p t := sqrt_pos.mpr ((half_pos (pos y hy)).trans_le (le_max_left _ _))
  have cp : Continuous p := by unfold p; exact (continuous_const.max (potC x m)).sqrt
  let g t := p t * drift m (p t)
  have cg : Continuous g := by
    unfold g drift
    exact cp.mul (((cp.pow 2).add continuous_const).div (continuous_const.mul (cp.pow 3))
      (fun t => by have := pp t; positivity))
  have agree t (ht : t ∈ Icc a b) : p =ᶠ[𝓝 t] (fun z => √(pot x m z)) := by
    have j := (half_lt_self (pos y hy)).trans_le (lo ht)
    filter_upwards [(potC x m).continuousAt.eventually (lt_mem_nhds j)] with z hz
    exact congrArg Real.sqrt (max_eq_right (le_of_lt hz))
  have sq t (ht : t ∈ Icc a b) : p t^2 = pot x m t := by
    rw [show p t = √(pot x m t) from (agree t ht).eq_of_nhds,sq_sqrt (pos t ht).le]
  refine ⟨⟨p,g,cp,cg,pp⟩,⟨fun t ht => (sq t ht).symm,?_⟩,fun _ _ => rfl⟩
  intro t ht
  change HasDerivAt p (2*g t*p t) t
  have dq : HasDerivAt (pot x m) (2*(exp t*x)^2) t := by
    convert ((((Real.hasDerivAt_exp t).mul_const x).pow 2).sub_const ((m:ℝ)^2)) using 1
    all_goals first | rfl | ring
  have h := (dq.sqrt (pos t ht).ne').congr_of_eventuallyEq (agree t ht)
  convert h using 1
  all_goals try rfl
  rw [← show p t = √(pot x m t) from (agree t ht).eq_of_nhds]
  unfold g drift
  have e : (exp t*x)^2 = p t^2+(m:ℝ)^2 := by have := sq t ht; unfold pot at this; linarith
  rw [e]
  have := pp t
  field_simp

variable {s : Scale}
theorem driftRate (xp : 0 < x) (fit : Fits s (pot x m) a b)
    (eq : ∀ t ∈ Icc a b, s.g t = s.p t * drift m (s.p t)) (t : ℝ) (ht : t ∈ Icc a b) :
    ∃ d, HasDerivAt (fun y => drift m (s.p y)) d t ∧
      d ≤ -2*s.p t*(drift m (s.p t))^2 ∧
      d + 4*s.p t*(drift m (s.p t))^2 ≤ 1/(exp t*x) := by
  have dp := fit.dp t ht
  rw [eq t ht] at dp
  have p := s.pos t
  refine ⟨_,((dp.pow 2).add_const ((m:ℝ)^2)).div ((dp.pow 3).const_mul 2) (by positivity),?_⟩
  have e := fit.square t ht
  unfold pot at e
  have yp := mul_pos (exp_pos t) xp
  have L : exp t*x ≤ s.p t + m := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) m)]
  unfold drift
  dsimp
  constructor
  · field_simp
    nlinarith only [show 0 ≤ (m:ℝ)^2*(s.p t)^2 by positivity,
      show 0 ≤ (m:ℝ)^4 by positivity]
  · field_simp
    rcases le_total (m:ℝ) (s.p t) with h|h
    · linarith only [mul_le_mul_of_nonneg_right (show exp t*x ≤ 2*s.p t by linarith)
        (show 0 ≤ s.p t ^ 4 by positivity),show 0 ≤ exp t*x*(m:ℝ)^4 by positivity]
    · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le h 4) yp.le,
        show 0 ≤ s.p t^5 by positivity]

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.driftRate

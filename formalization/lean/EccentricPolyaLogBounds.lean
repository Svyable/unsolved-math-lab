import EccentricPolyaLogPhase
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot Filter Topology
set_option maxHeartbeats 3200000
variable {m n : ℕ} {x a b : ℝ}

variable {s : Scale} {w : ℝ}
def adjust (z : Shot s a b w 0) (m : ℕ) (k : ℝ) (t : ℝ) :=
  z.θ t - (∫ u in a..t, s.p u) + drift m (s.p t)*(cos (2*z.θ t)+k)/2

theorem adjustRate (xp : 0 < x) (fit : Fits s (pot x m) a b)
    (eq : ∀ t ∈ Icc a b, s.g t = s.p t * drift m (s.p t))
    (z : Shot s a b w 0) (k t : ℝ) (ht : t ∈ Icc a b) :
    ∃ d, d ≤ -2*s.p t*(drift m (s.p t))^2 ∧
      d + 4*s.p t*(drift m (s.p t))^2 ≤ 1/(exp t*x) ∧
      HasDerivAt (adjust z m k)
        (d*(cos (2*z.θ t)+k)/2-s.p t*(drift m (s.p t))^2*sin (2*z.θ t)^2) t := by
  obtain ⟨d,hd,le⟩ := driftRate xp fit eq t ht
  have h : HasDerivAt z.θ (s.p t+s.p t*drift m (s.p t)*sin (2*z.θ t)) t := by
    simpa only [rhs,eq t ht,zero_div,zero_mul,add_zero] using z.ode t ht
  have j : HasDerivAt (fun y => ∫ u in a..y, s.p u) (s.p t) t :=
    integral_hasDerivAt_right (s.cp.intervalIntegrable _ _) (s.cp.stronglyMeasurableAtFilter _ _)
      s.cp.continuousAt
  refine ⟨d,le.1,le.2,?_⟩
  convert (h.sub j).add ((hd.mul (((h.const_mul 2).cos).add_const k)).div_const 2) using 1
  all_goals first | rfl | ring

theorem logBounds (xp : 0 < x) (ab : a ≤ b) (fit : Fits s (pot x m) a b)
    (eq : ∀ t ∈ Icc a b, s.g t = s.p t * drift m (s.p t)) :
    (∫ u in a..b, √(pot x m u)) ≤ (solve s ab 0 0).θ b + 1/(exp a*x) ∧
    (solve s ab (π/2) 0).θ b ≤ (∫ u in a..b, √(pot x m u))+π/2 := by
  have ie : (∫ u in a..b, √(pot x m u)) = ∫ u in a..b, s.p u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ab]
    intro t ht
    change √(pot x m t) = s.p t
    rw [fit.square t ht,sqrt_sq (s.pos t).le]
  rw [ie]
  have dp : 0 ≤ drift m (s.p b) := by unfold drift; have := s.pos b; positivity
  constructor
  · let z := solve s ab 0 0
    have H (t : ℝ) (ht : t ∈ Icc a b) :
        ∃ v, HasDerivAt (fun t => adjust z m (-1) t - 1/(exp t*x)) v t ∧ 0 ≤ v := by
      obtain ⟨d,le,bound,h⟩ := adjustRate xp fit eq z (-1) t ht
      have yp := mul_pos (exp_pos t) xp
      let u := 2*z.θ t
      have e : sin u^2 ≤ 2*(1-cos u) := by
        linarith only [sin_sq_add_cos_sq u,sq_nonneg (1-cos u)]
      have dy : HasDerivAt (fun t => 1/(exp t*x)) (-(1/(exp t*x))) t := by
        convert (hasDerivAt_const t (1:ℝ)).div ((Real.hasDerivAt_exp t).mul_const x) yp.ne' using 1
        all_goals first | rfl | (field_simp; ring)
      refine ⟨_,h.sub dy,?_⟩
      change 0 ≤ d*(cos u + -1)/2-s.p t*(drift m (s.p t))^2*sin u^2 - -(1/(exp t*x))
      linarith only [mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr (cos_le_one u)),
        mul_le_mul_of_nonneg_left e (mul_nonneg (s.pos t).le (sq_nonneg (drift m (s.p t)))),
        mul_le_mul_of_nonneg_left (neg_one_le_cos u) (one_div_pos.mpr yp).le]
    choose v h hv using H
    have mono : MonotoneOn (fun t => adjust z m (-1) t - 1/(exp t*x)) (Icc a b) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
        (fun t ht => (h t ht).continuousAt.continuousWithinAt)
        (f' := fun t => deriv (fun t => adjust z m (-1) t - 1/(exp t*x)) t)
        (fun t ht => (h t (interior_subset ht)).differentiableAt.hasDerivAt.hasDerivWithinAt)
      intro t ht
      rw [(h t (interior_subset ht)).deriv]
      exact hv t (interior_subset ht)
    have y := mono (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
    dsimp only [adjust] at y
    rw [z.start,mul_zero,cos_zero,integral_same] at y
    change _ ≤ z.θ b + 1/(exp a*x)
    linarith only [y,show 0 ≤ 1/(exp b*x) by positivity,mul_nonneg dp (sub_nonneg.mpr (cos_le_one (2*z.θ b)))]
  · let z := solve s ab (π/2) 0
    have H (t : ℝ) (ht : t ∈ Icc a b) :
        ∃ v, HasDerivAt (adjust z m 1) v t ∧ v ≤ 0 := by
      obtain ⟨d,le,bound,h⟩ := adjustRate xp fit eq z 1 t ht
      refine ⟨_,h,?_⟩
      have p := s.pos t
      have dn : d ≤ 0 := le.trans (by nlinarith [mul_nonneg p.le (sq_nonneg (drift m (s.p t)))])
      exact sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg dn (by linarith [neg_one_le_cos (2*z.θ t)]))
          (by norm_num)).trans (by positivity))
    choose v h hv using H
    have mono : AntitoneOn (adjust z m 1) (Icc a b) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
        (fun t ht => (h t ht).continuousAt.continuousWithinAt)
        (f' := fun t => deriv (adjust z m 1) t)
        (fun t ht => (h t (interior_subset ht)).differentiableAt.hasDerivAt.hasDerivWithinAt)
      intro t ht
      rw [(h t (interior_subset ht)).deriv]
      exact hv t (interior_subset ht)
    have y := mono (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
    unfold adjust at y
    rw [z.start,show 2*(π/2) = π by ring,cos_pi,integral_same] at y
    change z.θ b ≤ _
    linarith only [y,show 0 ≤ 1/(exp b*x) by positivity,mul_nonneg dp (show 0 ≤ cos (2*z.θ b)+1 by linarith [neg_one_le_cos (2*z.θ b)])]

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.logBounds

import EccentricPolyaPhase
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Scaled Prüfer shooting for -u'' - p²u = E u.  All parameters are real.
Solve on a larger compact interval to retain ordinary derivatives at the ends. -/
noncomputable section
namespace EccentricPolya.Shoot
open Real Set Filter Topology MeasureTheory
open scoped NNReal
set_option maxHeartbeats 1200000

structure Scale where
  p : ℝ → ℝ
  g : ℝ → ℝ
  cp : Continuous p
  cg : Continuous g
  pos : ∀ t, 0 < p t

variable (s : Scale) {a b : ℝ}

def rhs (E t x : ℝ) := s.p t + s.g t * sin (2*x) + E / s.p t * sin x ^ 2

theorem bounds (E a b : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith K (rhs s E t) ∧
      (∀ x, ‖rhs s E t x‖ ≤ K) ∧ 1 / s.p t ≤ K := by
  let m t := |s.p t| + 2*|s.g t| + |E/s.p t| + 1/s.p t
  have cm : Continuous m := by
    have := s.cp
    have := s.cg
    unfold m
    fun_prop (disch := exact fun t => (s.pos t).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cm.continuousOn (s := Icc a b))
  refine ⟨C.toNNReal,?_⟩
  intro t ht
  have h : m t ≤ C.toNNReal := (le_abs_self _).trans ((hC t ht).trans (Real.le_coe_toNNReal _))
  unfold m at h
  have z := div_nonneg zero_le_one (s.pos t).le
  have l : 2*|s.g t|+|E/s.p t| ≤ C.toNNReal := by linarith [abs_nonneg (s.p t)]
  refine ⟨?_,?_,by linarith [abs_nonneg (s.p t),abs_nonneg (s.g t),abs_nonneg (E/s.p t)]⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    have h1 := abs_sin_sub_sin_le (2*x) (2*y)
    have h2 := abs_cos_sub_cos_le (2*x) (2*y)
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h1 h2
    have h3 : |sin x^2-sin y^2| ≤ |x-y| := by
      rw [sin_sq_eq_half_sub,sin_sq_eq_half_sub,abs_le]
      constructor <;> linarith [(abs_le.mp h2).1,(abs_le.mp h2).2]
    rw [show rhs s E t x-rhs s E t y = s.g t*(sin (2*x)-sin (2*y))+
      E/s.p t*(sin x^2-sin y^2) by unfold rhs; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul_of_nonneg_left h1 (abs_nonneg (s.g t)),
      mul_le_mul_of_nonneg_left h3 (abs_nonneg (E/s.p t)),mul_le_mul_of_nonneg_right l (abs_nonneg (x-y))]
  · intro x
    rw [Real.norm_eq_abs]
    unfold rhs
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_mul,abs_pow]
    linarith [mul_le_of_le_one_right (abs_nonneg (s.g t)) (abs_sin_le_one (2*x)),
      mul_le_of_le_one_right (abs_nonneg (E/s.p t))
        (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one x) (n := 2)),abs_nonneg (s.g t)]

structure Shot (a b x E : ℝ) where
  θ : ℝ → ℝ
  start : θ a = x
  ode : ∀ t ∈ Icc a b, HasDerivAt θ (rhs s E t (θ t)) t

def solve (ab : a ≤ b) (x E : ℝ) : Shot s a b x E := Classical.choice (by
  obtain ⟨K,h⟩ := bounds s E (a-1) (b+1)
  let t₀ : Icc (a-1) (b+1) := ⟨a,by constructor <;> linarith⟩
  let R : ℝ≥0 := K * (b+1-a).toNNReal
  have pic : IsPicardLindelof (rhs s E) t₀ x R 0 K K := by
    constructor
    · exact fun t ht => (h t ht).1.lipschitzOnWith
    · intro y _
      have := s.cp
      have := s.cg
      apply Continuous.continuousOn
      unfold rhs
      fun_prop (disch := exact fun t => (s.pos t).ne')
    · exact fun t ht y _ => (h t ht).2.1 y
    · simp only [t₀,R,NNReal.coe_mul,NNReal.coe_zero,sub_zero]
      rw [max_eq_left (by linarith : a-(a-1) ≤ b+1-a)]
      exact mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal _) K.coe_nonneg
  obtain ⟨θ,st,ode⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨⟨θ,st,?_⟩⟩
  intro t ht
  have hu : t ∈ Ioo (a-1) (b+1) := by constructor <;> linarith [ht.1,ht.2]
  exact (ode t (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))

variable {s} {x E F : ℝ}

theorem Shot.cont (u : Shot s a b x E) : ContinuousOn u.θ (Icc a b) :=
  fun t ht => (u.ode t ht).continuousAt.continuousWithinAt

theorem close (u : Shot s a b x E) (v : Shot s a b x F) {K : ℝ≥0}
    (h : ∀ t ∈ Icc a b, LipschitzWith K (rhs s E t) ∧
      (∀ y, ‖rhs s E t y‖ ≤ K) ∧ 1 / s.p t ≤ K) (ab : a ≤ b) :
    dist (u.θ b) (v.θ b) ≤ gronwallBound 0 K (0 + |F-E| *K) (b-a) := by
  apply dist_le_of_approx_trajectories_ODE_of_mem (s := fun _ => univ)
    (v := rhs s E) (fun t ht => (h t (Ico_subset_Icc_self ht)).1.lipschitzOnWith)
    u.cont (fun t ht => (u.ode t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ => (dist_self _).le) (fun _ _ => trivial)
    v.cont (fun t ht => (v.ode t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    _ (fun _ _ => trivial) (by rw [u.start,v.start,dist_self]) b (right_mem_Icc.mpr ab)
  intro t ht
  rw [Real.dist_eq,show rhs s F t (v.θ t)-rhs s E t (v.θ t) =
    (F-E)*(1/s.p t)*sin (v.θ t)^2 by unfold rhs; ring,abs_mul,abs_mul,
    abs_of_pos (one_div_pos.mpr (s.pos t)),abs_pow]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (one_div_pos.mpr (s.pos t)).le)
    (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))).trans
      (mul_le_mul_of_nonneg_left (h t (Ico_subset_Icc_self ht)).2.2 (abs_nonneg _))

theorem terminalContinuous (s : Scale) (ab : a ≤ b) (x : ℝ) :
    Continuous fun E => (solve s ab x E).θ b := by
  rw [continuous_iff_continuousAt]
  intro E
  obtain ⟨K,h⟩ := bounds s E a b
  have c : Continuous fun F : ℝ => gronwallBound 0 K (0+|F-E| *K) (b-a) :=
    (gronwallBound_continuous_ε 0 K (b-a)).comp (by fun_prop : Continuous fun F : ℝ => 0+|F-E| *K)
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨δ,hd,lt⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := E)) ε he
  refine ⟨δ,hd,fun {F} hf => ?_⟩
  have l := lt hf
  simp only [sub_self,abs_zero,zero_mul,add_zero,gronwallBound_ε0_δ0,Real.dist_eq,sub_zero] at l
  rw [dist_comm]
  exact lt_of_le_of_lt (close (solve s ab x E) (solve s ab x F) h ab) ((le_abs_self _).trans_lt l)

theorem endSign {f : ℝ → ℝ} {d : ℝ} (ab : a < b) (h : HasDerivAt f d b)
    (mx : ∀ t ∈ Icc a b, f t ≤ f b) : 0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h).1
  filter_upwards [Ico_mem_nhdsLT ab] with t ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (mx t (Ico_subset_Icc_self ht)))
    (sub_nonpos.mpr ht.2.le)

theorem order (u : Shot s a b x E) (v : Shot s a b x F) (le : E ≤ F) :
    ∀ t ∈ Icc a b, u.θ t ≤ v.θ t := by
  obtain ⟨K,h⟩ := bounds s E a b
  intro t ht
  suffices ∀ δ ∈ Ioi (0:ℝ), u.θ t ≤ v.θ t + δ*exp ((K+1:ℝ)*(t-a)) by
    have r := continuousWithinAt_const.closure_le
      (show (0:ℝ) ∈ closure (Ioi (0:ℝ)) by simp)
      (show ContinuousWithinAt (fun δ => v.θ t + δ*exp ((K+1:ℝ)*(t-a))) (Ioi 0) 0 by fun_prop) this
    simpa using r
  intro δ hd
  change 0 < δ at hd
  let r y := δ*exp (((K:ℝ)+1)*(y-a))
  have dr y : HasDerivAt r (r y*(K+1:ℝ)) y := by
    convert ((((hasDerivAt_id' y).sub_const a).const_mul ((K:ℝ)+1)).exp.const_mul δ) using 1
    all_goals first | rfl | ring
  apply image_le_of_deriv_right_lt_deriv_boundary' u.cont
    (fun y hy => (u.ode y (Ico_subset_Icc_self hy)).hasDerivWithinAt)
    (B := fun y => v.θ y + r y) _
    (v.cont.add (fun y _ => (dr y).continuousAt.continuousWithinAt))
    (fun y hy => ((v.ode y (Ico_subset_Icc_self hy)).add (dr y)).hasDerivWithinAt) _ ht
  · rw [u.start,v.start]; exact le_add_of_nonneg_right (by unfold r; positivity)
  · intro y hy eq
    have pos : 0 < r y := by unfold r; positivity
    have lip := (h y (Ico_subset_Icc_self hy)).1.dist_le_mul (u.θ y) (v.θ y)
    rw [Real.dist_eq,Real.dist_eq,eq,add_sub_cancel_left,abs_of_pos pos] at lip
    have inc : rhs s E y (v.θ y) ≤ rhs s F y (v.θ y) := by
      unfold rhs
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right le (s.pos y).le) (sq_nonneg _))
    rw [eq]
    linarith only [(abs_le.mp lip).2,inc,pos]

/-- A terminal Neumann level cannot occur at two energies. -/
theorem separate (ab : a < b) (u : Shot s a b x E) (v : Shot s a b x F)
    (lt : E < F) (eq : u.θ b = v.θ b) (hit : cos (u.θ b) = 0) : False := by
  have hb := right_mem_Icc.mpr ab.le
  have m := endSign ab ((u.ode b hb).sub (v.ode b hb)) (by
    intro t ht; rw [Pi.sub_apply,Pi.sub_apply,eq,sub_self]; exact sub_nonpos.mpr (order u v lt.le t ht))
  have si : sin (u.θ b)^2 = 1 := by simpa [hit] using sin_sq_add_cos_sq (u.θ b)
  rw [← eq] at m
  unfold rhs at m
  rw [si] at m
  linarith [div_lt_div_of_pos_right lt (s.pos b)]

theorem nonneg (u : Shot s a b x E) (hx : 0 ≤ x) :
    ∀ t ∈ Icc a b, 0 ≤ u.θ t := by
  intro t ht
  apply image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => 0)
    continuousOn_const (fun y _ => (hasDerivAt_const y (0:ℝ)).hasDerivWithinAt)
    (by rwa [u.start]) u.cont (fun y hy => (u.ode y (Ico_subset_Icc_self hy)).hasDerivWithinAt) _ ht
  intro y _ e
  rw [← e]
  simpa [rhs] using s.pos y

theorem below (u : Shot s a b x E) (ab : a < b) (hx : x ≤ π/2)
    (low : ∀ t ∈ Icc a b, s.p t^2 + E < 0) : u.θ b < π/2 := by
  have vel t (ht : t ∈ Icc a b) : rhs s E t (π/2) < 0 := by
    unfold rhs
    rw [show 2*(π/2) = π by ring,sin_pi,sin_pi_div_two]
    have d := (div_lt_iff₀ (s.pos t)).2 (show E < -s.p t*s.p t by linarith [low t ht])
    linarith
  have bound : ∀ t ∈ Icc a b, u.θ t ≤ π/2 := by
    intro t ht
    apply image_le_of_deriv_right_lt_deriv_boundary u.cont
      (fun y hy => (u.ode y (Ico_subset_Icc_self hy)).hasDerivWithinAt)
      (by rwa [u.start]) (fun y => hasDerivAt_const y (π/2)) _ ht
    intro y hy e; rw [e]; exact vel y (Ico_subset_Icc_self hy)
  have hb := right_mem_Icc.mpr ab.le
  refine (bound b hb).lt_of_ne fun e => ?_
  have l := endSign ab (u.ode b hb) (by rw [e]; exact bound)
  rw [e] at l
  exact (vel b hb).not_ge l

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.terminalContinuous
#print axioms EccentricPolya.Shoot.separate

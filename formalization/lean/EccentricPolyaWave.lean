import Mathlib.Tactic.LinearCombination
import EccentricPolyaShoot

noncomputable section
namespace EccentricPolya.Shoot
open Real Set Filter MeasureTheory intervalIntegral
set_option maxHeartbeats 1600000

/-- Classical solution in physical coordinates. The second component is u'. -/
structure Wave (q : ℝ → ℝ) (a b E : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  du : ∀ t ∈ Icc a b, HasDerivAt u (v t) t
  dv : ∀ t ∈ Icc a b, HasDerivAt v (-(q t + E)*u t) t

structure Fits (s : Scale) (q : ℝ → ℝ) (a b : ℝ) : Prop where
  square : ∀ t ∈ Icc a b, q t = s.p t ^ 2
  dp : ∀ t ∈ Icc a b, HasDerivAt s.p (2*s.g t*s.p t) t

variable {s : Scale} {q : ℝ → ℝ} {a b x E : ℝ}

theorem Wave.cu (w : Wave q a b E) : ContinuousOn w.u (Icc a b) :=
  fun t ht => (w.du t ht).continuousAt.continuousWithinAt

theorem Wave.cv (w : Wave q a b E) : ContinuousOn w.v (Icc a b) :=
  fun t ht => (w.dv t ht).continuousAt.continuousWithinAt

theorem Fits.cont (h : Fits s q a b) : ContinuousOn q (Icc a b) :=
  (s.cp.pow 2).continuousOn.congr h.square

theorem primitive {f : ℝ → ℝ} (ab : a ≤ b) (c : ContinuousOn f (Icc a b)) :
    ∃ R : ℝ → ℝ, R a = 1 ∧ (∀ t, 0 < R t) ∧
      ∀ t ∈ Icc a b, HasDerivAt R (R t * f t) t := by
  let F := IccExtend ab (Icc a b |>.domRestrict f)
  have cf : Continuous F := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp c)
  refine ⟨fun x => exp (∫ y in a..x, F y), by simp, fun _ => exp_pos _, ?_⟩
  intro t ht
  have e : F t = f t := IccExtend_of_mem ab _ ht
  have d := integral_hasDerivAt_right (cf.intervalIntegrable a t)
    (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
  rw [e] at d
  exact d.exp

/-- Reconstruct a nonvanishing phase-space vector with unit initial amplitude. -/
theorem represent (ab : a ≤ b) (h : Fits s q a b) (z : Shot s a b x E) :
    ∃ (w : Wave q a b E) (R : ℝ → ℝ), R a = 1 ∧ (∀ t, 0 < R t) ∧
      ∀ t, w.u t = R t*sin (z.θ t) ∧ w.v t = s.p t*R t*cos (z.θ t) := by
  let f t := -2*s.g t*cos (z.θ t)^2 - E/s.p t*sin (z.θ t)*cos (z.θ t)
  have c : ContinuousOn f (Icc a b) := by
    have cp := s.cp
    have cg := s.cg
    have ct := z.cont
    unfold f
    fun_prop (disch := intros; exact (s.pos _).ne')
  obtain ⟨R,ra,rp,dr⟩ := primitive ab c
  let u t := R t*sin (z.θ t)
  let v t := s.p t*R t*cos (z.θ t)
  have du t (ht : t ∈ Icc a b) : HasDerivAt u (v t) t := by
    convert (dr t ht).mul (z.ode t ht).sin using 1
    all_goals try rfl
    unfold v f rhs
    rw [sin_two_mul]
    have hp := s.pos t
    field_simp
    ring
  have dv t (ht : t ∈ Icc a b) : HasDerivAt v (-(q t+E)*u t) t := by
    convert ((h.dp t ht).mul (dr t ht)).mul (z.ode t ht).cos using 1
    all_goals try rfl
    unfold u f rhs
    rw [h.square t ht,sin_two_mul]
    have hp := s.pos t
    have c1 := sin_sq_add_cos_sq (z.θ t)
    field_simp
    simp only [Pi.mul_apply]
    linear_combination (s.p t*E*R t*sin (z.θ t)+2*(s.p t)^2*R t*cos (z.θ t)*s.g t)*c1
  exact ⟨⟨u,v,du,dv⟩,R,ra,rp,fun _ => ⟨rfl,rfl⟩⟩

theorem reconstruct (ab : a ≤ b) (h : Fits s q a b) (z : Shot s a b x E) :
    ∃ w : Wave q a b E, w.u a = sin x ∧ w.v a = s.p a * cos x ∧
      (w.u b = 0 ↔ sin (z.θ b) = 0) ∧ (w.v b = 0 ↔ cos (z.θ b) = 0) := by
  obtain ⟨w,R,ra,rp,hR⟩ := represent ab h z
  refine ⟨w,?_,?_,?_,?_⟩ <;>
    simp [(hR a).1,(hR a).2,(hR b).1,(hR b).2,ra,z.start,(rp b).ne',(s.pos b).ne']

/-- Uniqueness on the closed interval, including both traces. -/
theorem zeroData (w : Wave q a b E) (cq : ContinuousOn q (Icc a b))
    (u0 : w.u a = 0) (v0 : w.v a = 0) :
    ∀ t ∈ Icc a b, w.u t = 0 ∧ w.v t = 0 := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cq.add (continuousOn_const (c := E)))
  let f t := (w.u t,w.v t)
  have c : ContinuousOn f (Icc a b) := w.cu.prodMk w.cv
  have z := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := max C 1) c
    (fun t ht => ((w.du t (Ico_subset_Icc_self ht)).prodMk
      (w.dv t (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (by simp [f,u0,v0]) (by
      intro t ht
      simp only [f,Prod.norm_def,norm_mul,norm_neg]
      apply max_le
      · exact (le_max_right _ _).trans (le_mul_of_one_le_left
          (le_trans (norm_nonneg _) (le_max_right _ _)) (le_max_right _ _))
      · exact mul_le_mul ((hC t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
          (le_max_left _ _) (norm_nonneg _) (by positivity))
  intro t ht
  exact ⟨congrArg Prod.fst (z t ht),congrArg Prod.snd (z t ht)⟩

theorem proportional (u w : Wave q a b E) (cq : ContinuousOn q (Icc a b))
    (r : ℝ) (e : u.u a = r*w.u a) (d : u.v a = r*w.v a) :
    ∀ t ∈ Icc a b, u.u t = r*w.u t ∧ u.v t = r*w.v t := by
  let diff : Wave q a b E := {
    u := fun t => u.u t-r*w.u t
    v := fun t => u.v t-r*w.v t
    du := fun t ht => (u.du t ht).sub ((w.du t ht).const_mul r)
    dv := fun t ht => by
      convert (u.dv t ht).sub ((w.dv t ht).const_mul r) using 1
      all_goals first | rfl | ring }
  intro t ht
  obtain ⟨h,k⟩ := zeroData diff cq (sub_eq_zero.mpr e) (sub_eq_zero.mpr d) t ht
  exact ⟨sub_eq_zero.mp h,sub_eq_zero.mp k⟩

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.reconstruct
#print axioms EccentricPolya.Shoot.proportional
#print axioms EccentricPolya.Shoot.represent

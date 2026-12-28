import EccentricPolyaNeumann

noncomputable section
namespace EccentricPolya.Shoot
open Real Set MeasureTheory Filter Topology intervalIntegral
set_option maxHeartbeats 1600000
variable {q : ℝ → ℝ} {a b d : ℝ}

/-- The global extension only regularizes coefficients outside the interval.
On the interval the momentum and its derivative are exact. -/
theorem scale (ab : a ≤ b) (cq : Continuous q)
    (dq : ∀ t ∈ Icc a b, HasDerivAt q d t) (pos : ∀ t ∈ Icc a b, 0 < q t) :
    ∃ s : Scale, Fits s q a b ∧ ∀ t ∈ Icc a b, s.p t = √(q t) ∧ s.g t = d/(4*q t) := by
  obtain ⟨y,hy,m⟩ := isCompact_Icc.exists_isMinOn ⟨a,left_mem_Icc.mpr ab⟩ cq.continuousOn
  let p t := √(max (q y/2) (q t))
  have pp t : 0 < p t := sqrt_pos.mpr (lt_of_lt_of_le (half_pos (pos y hy)) (le_max_left _ _))
  have cp : Continuous p := by unfold p; fun_prop
  let g t := d/(4*p t^2)
  have cg : Continuous g := by
    unfold g
    exact continuous_const.div (continuous_const.mul (cp.pow _))
      (fun t => by have := pp t; positivity)
  have agree t (ht : t ∈ Icc a b) : p =ᶠ[𝓝 t] (fun x => √(q x)) := by
    have l : q y/2 < q t := (half_lt_self (pos y hy)).trans_le (m ht)
    filter_upwards [cq.continuousAt.eventually (lt_mem_nhds l)] with x hx
    exact congrArg Real.sqrt (max_eq_right (le_of_lt hx))
  have eq t ht : p t = √(q t) := (agree t ht).eq_of_nhds
  have sq t (ht : t ∈ Icc a b) : p t^2 = q t := by rw [eq t ht, sq_sqrt (pos t ht).le]
  refine ⟨⟨p,g,cp,cg,pp⟩,⟨fun t ht => (sq t ht).symm,?_⟩,?_⟩
  · intro t ht
    change HasDerivAt p (2*g t*p t) t
    have h := ((dq t ht).sqrt (pos t ht).ne').congr_of_eventuallyEq (agree t ht)
    rw [← eq t ht] at h
    convert h using 1
    all_goals try rfl
    unfold g
    have := pp t
    field_simp
    ring
  · intro t ht
    exact ⟨eq t ht,by change d/(4*p t^2) = _; rw [sq t ht]⟩

/-- Classical Neumann law with an actual angle solution, including zero
as an excluded energy at a terminal crossing. Angles are in radians. -/
theorem neumannLaw (ab : a < b) (cq : Continuous q)
    (dq : ∀ t ∈ Icc a b, HasDerivAt q d t) (pos : ∀ t ∈ Icc a b, 0 < q t) :
    (negativeN q a b).Finite ∧ ∃ θ : ℝ → ℝ, θ a = π/2 ∧
      (∀ t ∈ Icc a b, HasDerivAt θ (√(q t)+d/(4*q t)*sin (2*θ t)) t) ∧
      (negativeN q a b).ncard = ⌈(θ b - π/2)/π⌉₊ := by
  obtain ⟨s,fit,eq⟩ := scale ab.le cq dq pos
  let z := solve s ab.le (π/2) 0
  obtain ⟨fin,count⟩ := crossing fit ab z
  refine ⟨fin,z.θ,z.start,?_,count⟩
  intro t ht
  simpa only [rhs,(eq t ht).1,(eq t ht).2,zero_div,zero_mul,add_zero] using z.ode t ht

/-- Pull the dimensionless equation back along the physical action.
No asymptotic truncation or Sturm counting hypothesis is used. -/
theorem actionBound (ab : a < b) (cq : Continuous q)
    (dq : ∀ t ∈ Icc a b, HasDerivAt q d t) (pos : ∀ t ∈ Icc a b, 0 < q t)
    (hd : 0 ≤ d) :
    ∃ s : Scale, Fits s q a b ∧
      (∫ t in a..b, √(q t)) ≤ (solve s ab.le 0 0).θ b := by
  obtain ⟨s,fit,eq⟩ := scale ab.le cq dq pos
  refine ⟨s,fit,?_⟩
  suffices ∃ z : Shot s a b 0 0, (∫ t in a..b, √(q t)) ≤ z.θ b by
    obtain ⟨z,h⟩ := this
    exact h.trans (order z _ le_rfl b (right_mem_Icc.mpr ab.le))
  have integr t := (cq.sqrt.intervalIntegrable a t (μ := volume))
  rcases hd.eq_or_lt with h|h
  · subst d
    let θ x := ∫ t in a..x, √(q t)
    have ode t (ht : t ∈ Icc a b) : HasDerivAt θ (rhs s 0 t (θ t)) t := by
      simpa only [rhs,(eq t ht).1,(eq t ht).2,zero_div,zero_mul,add_zero] using
        integral_hasDerivAt_right (integr t) (cq.sqrt.stronglyMeasurableAtFilter _ _) cq.sqrt.continuousAt
    exact ⟨⟨θ,by simp [θ],ode⟩,le_rfl⟩
  let τ t := 2*s.p t^3/(3*d)
  have dt t (ht : t ∈ Icc a b) : HasDerivAt τ (s.p t) t := by
    convert (((fit.dp t ht).pow 3).const_mul 2).div_const (3*d) using 1
    all_goals try rfl
    rw [(eq t ht).2, fit.square t ht]
    have := s.pos t
    field_simp
    ring
  have diff : (∫ t in a..b, √(q t)) = τ b-τ a := by
    apply integral_eq_sub_of_hasDerivAt _ (integr b)
    rw [uIcc_of_le ab.le]
    intro t ht
    simpa only [(eq t ht).1] using dt t ht
  have mono : MonotoneOn τ (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (dt t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dt t (interior_subset ht)).hasDerivWithinAt) (fun t _ => (s.pos t).le)
  have l := left_mem_Icc.mpr ab.le
  have r := right_mem_Icc.mpr ab.le
  have ta : 0 < τ a := by unfold τ; have := s.pos a; positivity
  let aux : Scale := {
    p := fun _ => 1
    g := fun t => 1/(6*max (τ a) t)
    cp := continuous_const
    cg := continuous_const.div (continuous_const.mul (continuous_const.max continuous_id))
      (fun t => (mul_pos (by norm_num : (0:ℝ) < 6) (ta.trans_le (le_max_left _ t))).ne')
    pos := fun _ => zero_lt_one }
  have le := mono l r ab.le
  let w := solve aux le 0 0
  have ode t (ht : t ∈ Icc (τ a) (τ b)) :
      HasDerivAt w.θ (1+sin (2*w.θ t)/(6*t)) t := by
    convert w.ode t ht using 1
    simp only [rhs,aux,max_eq_right ht.1,zero_div,zero_mul,add_zero]
    ring
  have physical t (ht : t ∈ Icc a b) :
      HasDerivAt (w.θ ∘ τ) (rhs s 0 t (w.θ (τ t))) t := by
    have tm : τ t ∈ Icc (τ a) (τ b) := ⟨mono l ht ht.1,mono ht r ht.2⟩
    convert (ode _ tm).comp (h := τ) t (dt t ht) using 1
    all_goals try rfl
    simp only [rhs,zero_div,zero_mul,add_zero,(eq t ht).2,fit.square t ht]
    unfold τ
    have := s.pos t
    field_simp
    ring
  exact ⟨⟨w.θ ∘ τ,w.start,physical⟩,diff.le.trans (Phase.noLoss ta le w.start ode)⟩

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.neumannLaw
#print axioms EccentricPolya.Shoot.actionBound

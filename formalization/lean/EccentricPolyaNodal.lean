import EccentricPolyaPicone

noncomputable section
namespace EccentricPolya.Shoot
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 1600000
variable {s : Scale} {a b x c E : ℝ} {q u v : ℝ → ℝ}

def Shot.tail (z : Shot s a b x E) (hc : c ∈ Icc a b) :
    Shot s c b (z.θ c-π) E where
  θ t := z.θ t-π
  start := rfl
  ode t ht := by
    simpa only [rhs,zero_div,zero_mul,add_zero,
      show 2*(z.θ t-π) = 2*z.θ t-2*π by ring,sin_sub_two_pi,sin_sub_pi,neg_sq] using
      (z.ode t (Icc_subset_Icc hc.1 le_rfl ht)).sub_const π

private theorem strictEnd (z : Shot s a b x E) (hx : 0 ≤ x) (ac : a < c) (cb : c ≤ b) :
    0 < z.θ c := by
  apply (nonneg z hx c ⟨ac.le,cb⟩).lt_of_ne
  intro e
  have h := endSign ac (z.ode c ⟨ac.le,cb⟩).neg (by
    intro t ht
    simp only [Pi.neg_apply,neg_le_neg_iff,← e]
    exact nonneg z hx t (Icc_subset_Icc le_rfl cb ht))
  simp [rhs,← e] at h
  exact (s.pos c).not_ge h

theorem oneCell (ab : a < b) (cq : Continuous q) (fit : Fits s q a b)
    (z : Shot s a b x E) (start : x = 0 ∨ x = π/2) (cap : z.θ b ≤ π)
    (h : Sobolev a b u v) (l : x = 0 → u a = 0) (r : z.θ b ≤ π/2 ∨ u b = 0) :
    0 ≤ form (fun t => q t+E) a b u v := by
  have hx : 0 ≤ x := by rcases start with e|e <;> linarith [pi_pos]
  have ub t (ht : t ∈ Icc a b) (tb : t < b) : z.θ t < π := by
    by_contra! bad
    have p : 0 < z.θ b-π := strictEnd (z.tail ht) (sub_nonneg.mpr bad) tb le_rfl
    linarith
  obtain ⟨w,R,_,rp,e⟩ := represent ab.le fit z
  let W : Wave (fun t => q t+E) a b 0 := ⟨w.u,w.v,w.du,fun t ht => by
    simpa only [add_zero] using w.dv t ht⟩
  apply picone ab (cq.add continuous_const) W _ h
  all_goals dsimp only [W]
  · intro t ht zero
    rw [(e t).1] at zero
    rcases ht.1.eq_or_lt with ha|ha
    · subst t
      rcases start with f|f
      · exact l f
      · simp [z.start,f,(rp a).ne'] at zero
    have low := strictEnd z hx ha ht.2
    by_contra bad
    suffices high : z.θ t < π from id ((mul_pos (rp t) (sin_pos_of_pos_of_lt_pi low high)).ne' zero)
    rcases ht.2.eq_or_lt with hb|hb
    · subst t
      rcases r with g|g
      · linarith [pi_pos]
      · exfalso; exact (by assumption : u b ≠ 0) g
    · exact ub t ht hb
  · rcases start with f|f
    · exact .inr (l f)
    · left; simp [(e a).2,z.start,f]
  · rcases r with f|f
    · left
      rw [(e b).2]
      exact mul_nonneg (mul_pos (s.pos b) (rp b)).le
        (cos_nonneg_of_mem_Icc ⟨by linarith [strictEnd z hx ab le_rfl,pi_pos],f⟩)
    · exact .inr f
  · intro t ht
    rw [(e t).1]
    apply mul_nonneg (rp t).le
    apply sin_nonneg_of_mem_Icc
    refine ⟨nonneg z hx t ht,?_⟩
    rcases ht.2.eq_or_lt with f|f
    · rwa [f]
    · exact (ub t ht f).le

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.oneCell

import EccentricPolyaGridCut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot Filter Topology
set_option maxHeartbeats 3200000
variable {m n : ℕ} {x a b : ℝ}

variable {f g u v : ℝ → ℝ}

/-- Absolutely continuous pullback with an arbitrary L² derivative.
The shift in the zero-integral case keeps Lean's total integral from
conflating nonintegrability with an integral of zero. -/
theorem pullSob (ab : a < b) (lt : f a < f b)
    (df : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (cg : ContinuousOn g (Icc a b)) (pos : ∀ t ∈ Icc a b, 0 ≤ g t)
    (h : Sobolev (f a) (f b) u v) :
    Sobolev a b (u ∘ f) (fun t => v (f t)*g t) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (df t ht).continuousAt.continuousWithinAt
  have mono : MonotoneOn f (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) cf
      (fun t ht => (df t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => pos t (interior_subset ht))
  have mem : MapsTo f (Icc a b) (Icc (f a) (f b)) := fun t ht =>
    ⟨mono (left_mem_Icc.mpr ab.le) ht ht.1,mono ht (right_mem_Icc.mpr ab.le) ht.2⟩
  have sub (w : ℝ → ℝ) (x : ℝ) (hx : x ∈ Icc a b) :
      (∫ t in a..x, w (f t)*g t) = ∫ s in f a..f x, w s := by
    apply integral_comp_mul_deriv_of_deriv_nonneg (f:=f) (f':=g) (g:=w)
    · rw [uIcc_of_le hx.1]
      exact cf.mono (Icc_subset_Icc le_rfl hx.2)
    all_goals
      rw [min_eq_left hx.1,max_eq_right hx.1]
      intro t ht
      have j : t ∈ Icc a b := ⟨ht.1.le,ht.2.le.trans hx.2⟩
      first | exact df t j | exact pos t j
  have ig : IntervalIntegrable g volume a b := cg.intervalIntegrable_of_Icc ab.le
  have pull (w : ℝ → ℝ) (hw : IntervalIntegrable w volume (f a) (f b)) :
      IntervalIntegrable (fun t => w (f t)*g t) volume a b := by
    by_cases z : (∫ s in f a..f b, w s) = 0
    · have j : IntervalIntegrable (fun t => (w (f t)+1)*g t) volume a b := by
        apply intervalIntegrable_of_integral_ne_zero
        rw [sub (fun s => w s+1) b (right_mem_Icc.mpr ab.le),
          intervalIntegral.integral_add hw intervalIntegrable_const,z,zero_add,
          intervalIntegral.integral_const,smul_eq_mul,mul_one]
        exact (sub_pos.mpr lt).ne'
      simpa only [add_mul,one_mul,add_sub_cancel_right] using j.sub ig
    · exact intervalIntegrable_of_integral_ne_zero
        (by rw [sub w b (right_mem_Icc.mpr ab.le)]; exact z)
  refine ⟨pull v h.1,?_,h.2.2.1.comp cf mem,?_⟩
  · have j := (pull (fun t => v t^2) h.2.1).mul_continuousOn
      (show ContinuousOn g (uIcc a b) by rwa [uIcc_of_le ab.le])
    rw [show (fun t => (v (f t)*g t)^2) = (fun t => (v (f t)^2*g t)*g t) by funext; ring]
    exact j
  intro t ht
  rw [sub v t ht]
  exact h.2.2.2 _ (mem ht)

theorem expSub (a b : ℝ) (w : ℝ → ℝ) :
    (∫ t in a..b, w (exp t)*exp t) = ∫ s in exp a..exp b, w s :=
  integral_comp_mul_deriv_of_deriv_nonneg (f:=exp) (f':=exp) (g:=w)
    continuous_exp.continuousOn (fun t _ => Real.hasDerivAt_exp t) (fun t _ => (exp_pos t).le)

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.pullSob

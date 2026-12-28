import EccentricPolyaFinite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

noncomputable section
namespace EccentricPolya.Shoot
open Real Set Filter MeasureTheory intervalIntegral
set_option maxHeartbeats 1300000

/-- Complete the square with a nonsingular logarithmic derivative. -/
theorem wirtingerBelow {u v : ℝ → ℝ} (h : Sobolev 0 1 u v)
    (l : u 0 = 0) (r : u 1 = 0) {k : ℝ} (hk : 0 < k) (lt : k < π) :
    0 ≤ form (fun _ => k^2) 0 1 u v := by
  let y t := k*(t-1/2)
  let g t := -k*sin (y t)/cos (y t)
  have pos t (ht : t ∈ Icc (0:ℝ) 1) : 0 < cos (y t) := by
    apply cos_pos_of_mem_Ioo
    unfold y
    constructor <;> nlinarith [ht.1,ht.2]
  have dg t (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (-k^2-g t^2) t := by
    have dy : HasDerivAt y k t := by
      simpa only [y,mul_one] using (((hasDerivAt_id' t).sub_const (1/2)).const_mul k)
    convert (dy.sin.const_mul (-k)).div dy.cos (pos t ht).ne' using 1
    all_goals try rfl
    unfold g
    field_simp [(pos t ht).ne']
  have ag : AbsolutelyContinuousOnInterval g 0 1 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le zero_le_one]
    unfold g
    apply ContDiffOn.div
    · unfold y; fun_prop
    · unfold y; fun_prop
    · exact fun t ht => (pos t ht).ne'
  obtain ⟨iv,iv2,cu,ft⟩ := h
  let U x := ∫ t in (0:ℝ)..x, v t
  have au : AbsolutelyContinuousOnInterval U 0 1 :=
    iv.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have e t (ht : t ∈ Icc (0:ℝ) 1) : U t = u t := by simpa [U,l] using (ft t ht).symm
  let W t := g t * U t * U t
  have aw : AbsolutelyContinuousOnInterval W 0 1 := (ag.fun_mul au).fun_mul au
  have z : (∫ t in (0:ℝ)..1, deriv W t) = 0 := by
    rw [aw.integral_deriv_eq_sub]
    simp [W,e 1 (right_mem_Icc.mpr zero_le_one),e 0 (left_mem_Icc.mpr zero_le_one),l,r]
  apply le_trans z.ge
  unfold form
  have isq : IntervalIntegrable (fun t => u t ^ 2) volume 0 1 := (cu.pow 2).intervalIntegrable_of_Icc zero_le_one
  apply integral_mono_ae_restrict zero_le_one aw.intervalIntegrable_deriv
    (iv2.sub (isq.const_mul (k^2)))
  rw [Filter.EventuallyLE,ae_restrict_iff' measurableSet_Icc]
  filter_upwards [iv.ae_hasDerivAt_integral] with t ht mem
  have du : HasDerivAt U (v t) t := ht (by rwa [uIcc_of_le zero_le_one]) 0 (by simp)
  have dw := (((dg t mem).mul du).mul du).deriv
  change deriv (g*U*U) t ≤ v t^2-k^2*u t^2
  rw [dw,Pi.mul_apply,e t mem]
  linarith only [sq_nonneg (v t-g t*u t)]

/-- The first Dirichlet eigenvalue at equality contributes no negative
direction. Take the limit only in a scalar polynomial in k. -/
theorem wirtinger {u v : ℝ → ℝ} (h : Sobolev 0 1 u v)
    (l : u 0 = 0) (r : u 1 = 0) : 0 ≤ form (fun _ => π^2) 0 1 u v := by
  have e k : form (fun _ => k^2) 0 1 u v =
      (∫ t in (0:ℝ)..1, v t^2) - k^2 * ∫ t in (0:ℝ)..1, u t^2 := by
    have c : IntervalIntegrable (fun t => u t^2) volume 0 1 :=
      (h.2.2.1.pow 2).intervalIntegrable_of_Icc zero_le_one
    unfold form
    rw [intervalIntegral.integral_sub h.2.1 (c.const_mul _),intervalIntegral.integral_const_mul]
  have c : Continuous (fun k : ℝ => form (fun _ => k^2) 0 1 u v) := by
    simp_rw [e]; fun_prop
  exact continuousWithinAt_const.closure_le
    (show π ∈ closure (Ioo (0:ℝ) π) by rw [closure_Ioo pi_pos.ne]; exact right_mem_Icc.mpr pi_pos.le)
    c.continuousWithinAt (fun _ ht => wirtingerBelow h l r ht.1 ht.2)

theorem threshold : index true (fun _ => π^2) 0 1 = 0 := by
  apply le_antisymm _ (by simp)
  refine iSup_le fun n => iSup_le fun h => ?_
  obtain ⟨U,V,ok⟩ := h
  cases n with
  | zero => simp
  | succ n =>
    let z : Fin (n+1) → ℝ := fun _ => 1
    have nz : z ≠ 0 := fun e => one_ne_zero (congrFun e 0)
    obtain ⟨s,b,neg⟩ := ok z
    exact ((neg nz).not_ge (wirtinger s (b rfl).1 (b rfl).2)).elim

theorem sharp {C : ℝ} (universal : ∀ A B : ℝ,
    (∫ t in (0:ℝ)..1, √(A+B*t))/π - C ≤
      ((index true (fun t => A+B*t) 0 1).toNat : ℝ)) : 1 ≤ C := by
  have h := universal (π^2) 0
  simp [threshold,intervalIntegral.integral_const,sqrt_sq pi_pos.le,pi_pos.ne'] at h
  linarith

/-- At exactly π, count the constant and exclude the first cosine. -/
theorem firstNeumann : (negativeN (fun _ => π^2) 0 1).ncard = 1 := by
  let s : Scale := ⟨fun _ => π,fun _ => 0,continuous_const,continuous_const,fun _ => pi_pos⟩
  have fit : Fits s (fun _ => π^2) 0 1 :=
    ⟨fun _ _ => rfl,fun t _ => by simp [s]; exact hasDerivAt_const t π⟩
  let z : Shot s 0 1 (π/2) 0 := {
    θ := fun t => π/2+π*t
    start := by simp
    ode := fun t _ => by simpa [s,rhs] using (((hasDerivAt_id' t).const_mul π).const_add (π/2)) }
  rw [(crossing fit zero_lt_one z).2]
  simp [z,pi_pos.ne']

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.sharp
#print axioms EccentricPolya.Shoot.threshold
#print axioms EccentricPolya.Shoot.firstNeumann

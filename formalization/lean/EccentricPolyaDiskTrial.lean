import EccentricPolyaDiskGlue
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot
set_option maxHeartbeats 3000000
variable {m n : ℕ} {x a b : ℝ}

theorem Piece.radial {u v : ℝ → ℝ} (w : Piece m 0 1 u v) : Radial u v := by
  obtain ⟨iv,iq,cu,ft⟩ := w.reg
  refine ⟨?_,(continuousOn_id.mul (cu.pow 2)).intervalIntegrable_of_Icc zero_le_one,
    iq.continuousOn_mul continuousOn_id⟩
  intro t tp ht
  refine ⟨subdisk iv tp.le ht le_rfl,subdisk iq tp.le ht le_rfl,
    cu.mono (Icc_subset_Icc tp.le le_rfl),?_⟩
  intro s hs
  linarith only [ft s ⟨tp.le.trans hs.1,hs.2⟩,ft t ⟨tp.le,ht⟩,
    integral_add_adjacent_intervals (subdisk iv le_rfl tp.le ht) (subdisk iv tp.le hs.1 hs.2)]

theorem Patch.realize (w : Patch m x 0 1 n) : n ≤ modes m x := by
  classical
  obtain ⟨I,fi,ci,U,V,h⟩ := w
  let f : Channel (I → ℝ) m := ⟨U,V,fun z => ⟨(h z).1.radial,(h z).1.ang⟩⟩
  obtain ⟨d,le,L,nonneg⟩ := f.annihilator x
  by_contra! big
  obtain ⟨z,ne,ker⟩ := Analytic.escape L (by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,ci]; exact le.trans_lt big)
  have a := nonneg z ker
  change 0 ≤ action m x (U z) (V z) at a
  rw [evalAction (h z).1.radial (h z).1.ang] at a
  exact ((h z).2 ne).not_ge a

theorem emptyPatch (m : ℕ) (x a b : ℝ) : Patch m x a b 0 := by
  refine ⟨Empty,inferInstance,by simp,0,0,fun z => ⟨⟨?_,rfl,rfl,?_⟩,
    fun ne => (ne (Subsingleton.elim _ _)).elim⟩⟩
  · simp [Sobolev,intervalIntegrable_const]; exact ⟨intervalIntegrable_const,continuousOn_const⟩
  · unfold angular; simp [intervalIntegrable_const]

def gain (x a b : ℝ) (m : ℕ) := ⌈(b-a)*(arc (a*x) m/b)/π⌉₊ - 1

theorem shellTrial (ap : 0 < a) (ab : a < b) (x : ℝ) (m : ℕ) :
    Patch m x a b (gain x a b m) := by
  let p := arc (a*x) m/b
  let n := gain x a b m
  by_cases hn : n = 0
  · rw [show gain x a b m = 0 from hn]
    exact emptyPatch _ _ _ _
  have bp := ap.trans ab
  have lt : (n:ℝ) < (b-a)*p/π := Nat.lt_ceil.mp (by unfold n gain at hn ⊢; unfold p; omega)
  have pp : 0 < p := pos_of_mul_pos_right
    (lt_of_le_of_lt (by positivity) ((lt_div_iff₀ pi_pos).mp lt)) (sub_nonneg.mpr ab.le)
  have target : (n:ℝ)*π < ∫ t in a..b, √(p^2+0*t) := by
    simp only [zero_mul,add_zero,sqrt_sq pp.le,intervalIntegral.integral_const,smul_eq_mul]
    exact (lt_div_iff₀ pi_pos).mp lt
  have tr : Negative true (fun _ => p^2) a b n := by
    simpa only [zero_mul,add_zero] using trialSpace ab target
  obtain ⟨U,V,h⟩ := tr
  refine ⟨Fin n,inferInstance,Fintype.card_fin _,synth LinearMap.id U,synth LinearMap.id V,?_⟩
  intro z
  let u := mix z U
  let v := mix z V
  obtain ⟨sb,ends,neg⟩ := h z
  have cu : ContinuousOn u (Icc a b) := sb.2.2.1
  have ang : ContinuousOn (angular m u) (Icc a b) :=
    (continuousOn_const.mul (cu.pow 2)).div continuousOn_id
      (fun t ht => (ap.trans_le ht.1).ne')
  have w : Piece m a b u v := ⟨sb,(ends rfl).1,(ends rfl).2,ang.intervalIntegrable_of_Icc ab.le⟩
  refine ⟨w,fun nz => ?_⟩
  have bad := mul_neg_of_pos_of_neg bp (neg nz)
  unfold form at bad
  rw [← intervalIntegral.integral_const_mul] at bad
  have su : IntervalIntegrable (fun t => u t^2) volume a b :=
    (cu.pow 2).intervalIntegrable_of_Icc ab.le
  apply lt_of_le_of_lt _ bad
  apply integral_mono_on ab.le (w.int ab.le x) ((sb.2.1.sub (su.const_mul (p^2))).const_mul b)
  intro t ht
  have tp := ap.trans_le ht.1
  have z1 : (b*p)^2 = (a*x)^2-(m:ℝ)^2 := by
    have ar : 0 < arc (a*x) m := by rw [← mul_div_cancel₀ (arc (a*x) m) bp.ne']; exact mul_pos bp pp
    unfold p arc
    rw [mul_div_cancel₀ _ bp.ne',sq_sqrt (sqrt_pos.mp ar).le]
  have z2 : t*b*p^2 ≤ (t*x)^2-(m:ℝ)^2 := by
    linarith only [z1,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ap.le ht.1 2) (sq_nonneg x),
      mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ b*p^2 by positivity)]
  change density m x u v t ≤ b*(v t^2-p^2*u t^2)
  unfold density angular
  apply le_of_mul_le_mul_right _ tp
  rw [sub_mul,add_mul,div_mul_cancel₀ _ tp.ne']
  linarith only [mul_le_mul_of_nonneg_right z2 (sq_nonneg (u t)),
    mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ t*v t^2 by positivity)]

theorem radialFloor {δ : ℝ} (dp : 0 < δ) (k : ℕ) (x : ℝ) (m : ℕ) :
    Patch m x 0 (leftEdge δ k)
      (∑ j ∈ Finset.range k, gain x (leftEdge δ j) (leftEdge δ j+δ) m) := by
  induction k with
  | zero => rw [Finset.sum_range_zero]; exact emptyPatch _ _ _ _
  | succ k ih =>
    have a : 0 < leftEdge δ k := by unfold leftEdge; positivity
    have b : leftEdge δ k < leftEdge δ k+δ := by linarith
    rw [edgeStep,Finset.sum_range_succ]
    exact ih.add (shellTrial a b x m) a.le b.le

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.Patch.realize
#print axioms EccentricPolya.Disk.radialFloor

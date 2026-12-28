import EccentricPolyaSharp
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
namespace EccentricPolya.Shoot
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 1600000

variable {a b : ℝ} {q u v : ℝ → ℝ}

private theorem residual {y f : ℝ → ℝ} (ab : a < b)
    (cy : ContinuousOn y (Icc a b)) (cf : ContinuousOn f (Icc a b))
    (pos : ∀ t ∈ Icc a b, 0 ≤ y t) (z : ∀ t ∈ Icc a b, y t = 0 → f t = 0)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc a b, δ*f t ≤ ε*(y t+δ) := by
  let S := Icc a b ∩ f ⁻¹' Ici ε
  have compact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (cf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  by_cases ne : S.Nonempty
  · obtain ⟨t,ht,m⟩ := compact.exists_isMinOn ne (cy.mono inter_subset_left)
    obtain ⟨x,hx,M⟩ := isCompact_Icc.exists_isMaxOn ⟨a,left_mem_Icc.mpr ab.le⟩ cf
    have et : ε ≤ f t := ht.2
    have fp := ep.trans_le (et.trans (M ht.1))
    have yp := (pos t ht.1).lt_of_ne (fun e => (ep.trans_le et).ne (z t ht.1 e.symm).symm)
    let δ := ε*y t/f x
    have dp : 0 < δ := by unfold δ; positivity
    refine ⟨δ,dp,?_⟩
    intro w hw
    rcases le_total (f w) ε with h|h
    · linarith only [mul_le_mul_of_nonneg_left h dp.le,mul_nonneg ep.le (pos w hw)]
    · have yw : y t ≤ y w := m (show w ∈ S from ⟨hw,h⟩)
      have eq : δ*f x = ε*y t := div_mul_cancel₀ _ fp.ne'
      linarith only [eq,mul_le_mul_of_nonneg_left (M hw) dp.le,
        mul_le_mul_of_nonneg_left yw ep.le,mul_pos ep dp]
  refine ⟨1,one_pos,?_⟩
  intro t ht
  have h : f t ≤ ε := le_of_not_ge (fun e => ne ⟨t,ht,e⟩)
  linarith only [h,mul_nonneg ep.le (pos t ht)]

private theorem squareBound (ab : a < b) (cq : Continuous q)
    (h : Sobolev a b u v) (g g' : ℝ → ℝ)
    (dg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (cg : ContinuousOn g' (Icc a b))
    (l : g a*u a*u a ≤ 0) (r : 0 ≤ g b*u b*u b)
    (ε : ℝ) (cost : ∀ t ∈ Icc a b, (q t+g' t+g t^2)*u t^2 ≤ ε) :
    0 ≤ form q a b u v + (b-a)*ε := by
  have ag : AbsolutelyContinuousOnInterval g a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le ab.le,contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc ab)]
    exact ⟨fun t ht => (dg t ht).differentiableAt.differentiableWithinAt,
      cg.congr (fun t ht => (dg t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ab t ht))⟩
  obtain ⟨iv,iv2,cu,ft⟩ := h
  let U x := u a + ∫ t in a..x, v t
  have au : AbsolutelyContinuousOnInterval U a b :=
    (show AbsolutelyContinuousOnInterval (fun _ => u a) a b from
      contDiffOn_const.absolutelyContinuousOnInterval).add
    (iv.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  let W t := g t*U t*U t
  have aw : AbsolutelyContinuousOnInterval W a b := (ag.fun_mul au).fun_mul au
  have z : 0 ≤ ∫ t in a..b, deriv W t := by
    rw [aw.integral_deriv_eq_sub]
    unfold W
    have e t ht : U t = u t := (ft t ht).symm
    rw [e b (right_mem_Icc.mpr ab.le),e a (left_mem_Icc.mpr ab.le)]
    linarith
  have ci : IntervalIntegrable (fun t => v t^2-q t*u t^2) volume a b :=
    iv2.sub ((cq.continuousOn.mul (cu.pow 2)).intervalIntegrable_of_Icc ab.le)
  apply z.trans
  unfold form
  rw [show (b-a)*ε = ∫ _ in a..b, ε by rw [intervalIntegral.integral_const,smul_eq_mul],
    ← intervalIntegral.integral_add ci intervalIntegrable_const]
  apply integral_mono_ae_restrict ab.le aw.intervalIntegrable_deriv (ci.add intervalIntegrable_const)
  rw [Filter.EventuallyLE,ae_restrict_iff' measurableSet_Icc]
  filter_upwards [iv.ae_hasDerivAt_integral] with t ht mem
  have du : HasDerivAt U (v t) t :=
    (ht (by rwa [uIcc_of_le ab.le]) a (by simp)).const_add (u a)
  have dw := (((dg t mem).mul du).mul du).deriv
  change deriv (g*U*U) t ≤ v t^2-q t*u t^2+ε
  rw [dw,Pi.mul_apply,show U t = u t from (ft t mem).symm]
  linarith only [sq_nonneg (v t-g t*u t),cost t mem]

/-- Picone on a nodal interval. Replace y'/y by y'/(y+δ) and bound
the error uniformly using the vanishing traces at zeros of y. -/
theorem picone (ab : a < b) (cq : Continuous q) (w : Wave q a b 0)
    (pos : ∀ t ∈ Icc a b, 0 ≤ w.u t) (h : Sobolev a b u v)
    (z : ∀ t ∈ Icc a b, w.u t = 0 → u t = 0)
    (l : w.v a = 0 ∨ u a = 0) (r : 0 ≤ w.v b ∨ u b = 0) :
    0 ≤ form q a b u v := by
  by_contra! bad
  let ε := -form q a b u v/(2*(b-a))
  have ep : 0 < ε := div_pos (neg_pos.mpr bad) (mul_pos two_pos (sub_pos.mpr ab))
  obtain ⟨δ,dp,bound⟩ := residual (f:=fun t => q t*u t^2) ab w.cu
    (cq.continuousOn.mul (h.2.2.1.pow 2)) pos (fun t ht e => by simp [z t ht e]) ep
  let g t := w.v t/(w.u t+δ)
  have pp t ht : 0 < w.u t+δ := add_pos_of_nonneg_of_pos (pos t ht) dp
  have cg : ContinuousOn g (Icc a b) :=
    w.cv.div (w.cu.add continuousOn_const) (fun t ht => (pp t ht).ne')
  let G t := -q t*w.u t/(w.u t+δ)-g t^2
  have cG : ContinuousOn G (Icc a b) :=
    ((cq.neg.continuousOn.mul w.cu).div (w.cu.add continuousOn_const)
      (fun t ht => (pp t ht).ne')).sub (cg.pow 2)
  have dg t (ht : t ∈ Icc a b) : HasDerivAt g (G t) t := by
    convert (w.dv t ht).div ((w.du t ht).add_const δ) (pp t ht).ne' using 1
    all_goals try rfl
    unfold G g
    field_simp [(pp t ht).ne']
    ring
  have left : g a*u a*u a ≤ 0 := by rcases l with e|e <;> simp [g,e]
  have right : 0 ≤ g b*u b*u b := by
    rcases r with e|e
    · rw [mul_assoc]
      exact mul_nonneg (div_nonneg e (pp b (right_mem_Icc.mpr ab.le)).le) (mul_self_nonneg _)
    · simp [e]
  have s := squareBound ab cq h g G dg cG left right ε (by
    intro t ht
    unfold G
    rw [show (q t+(-q t*w.u t/(w.u t+δ)-g t^2)+g t^2)*u t^2 =
        δ*(q t*u t^2)/(w.u t+δ) by field_simp [(pp t ht).ne']; ring]
    exact (div_le_iff₀ (pp t ht)).mpr (bound t ht))
  have e : ε*(2*(b-a)) = -form q a b u v := div_mul_cancel₀ _ (by linarith)
  linarith

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.picone

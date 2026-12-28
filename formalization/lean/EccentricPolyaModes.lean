import EccentricPolyaAction

noncomputable section
namespace EccentricPolya.Shoot
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 1600000

/-- Physical eigenfunctions at a common boundary condition. Normalization and ordering are unnecessary. -/
structure Modes (q : ℝ → ℝ) (a b : ℝ) (n : ℕ) (D : Bool) where
  E : Fin n → ℝ
  neg : ∀ i, E i < 0
  inj : Function.Injective E
  w : ∀ i, Wave q a b (E i)
  left : ∀ i, (if D then (w i).u a else (w i).v a) = 0
  right : ∀ i, (if D then (w i).u b else (w i).v b) = 0
  live : ∀ i, ∃ t ∈ Icc a b, (w i).u t ≠ 0

variable {a b d : ℝ} {q : ℝ → ℝ} {n : ℕ}

theorem increasingModes (ab : a < b) (cq : Continuous q)
    (dq : ∀ t ∈ Icc a b, HasDerivAt q d t) (pos : ∀ t ∈ Icc a b, 0 < q t)
    (hd : 0 ≤ d) (target : (n:ℝ)*π < ∫ t in a..b, √(q t)) :
    Nonempty (Modes q a b n true) := by
  obtain ⟨s,fit,hi⟩ := actionBound ab cq dq pos hd
  have hits (i : Fin n) : ∃ E, E < 0 ∧
      (solve s ab.le 0 E).θ b = ((i.val:ℝ)+1)*π := by
    have le : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    apply shootLevel ab (by positivity)
    · linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) pi_pos.le,pi_pos]
    · exact (mul_le_mul_of_nonneg_right le pi_pos.le).trans_lt (target.trans_le hi)
  choose E neg eq using hits
  have inj : Function.Injective E := by
    intro i j h
    have e := eq i
    rw [h,eq] at e
    exact Fin.ext (by exact_mod_cast (add_right_cancel (mul_right_cancel₀ pi_pos.ne' e)).symm)
  choose w start slope finish _ using fun i => reconstruct ab.le fit (solve s ab.le 0 (E i))
  refine ⟨⟨E,neg,inj,w,fun i => by simp [start],?_,?_⟩⟩
  · intro i
    apply (finish i).mpr
    rw [eq]
    simpa using sin_nat_mul_pi (i.val+1)
  · intro i
    by_contra! hz
    have e : (w i).v a = 0 := by
      have l := ((w i).du a (left_mem_Icc.mpr ab.le)).hasDerivWithinAt (s := Icc a b)
      have r : HasDerivWithinAt (w i).u 0 (Icc a b) a :=
        (hasDerivWithinAt_const _ _ (0:ℝ)).congr hz (hz a (left_mem_Icc.mpr ab.le))
      have ud := uniqueDiffOn_Icc ab a (left_mem_Icc.mpr ab.le)
      exact (l.derivWithin ud).symm.trans (r.derivWithin ud)
    simp [slope,(s.pos a).ne'] at e

theorem modes (ab : a < b) (cq : Continuous q)
    (dq : ∀ t ∈ Icc a b, HasDerivAt q d t) (pos : ∀ t ∈ Icc a b, 0 < q t)
    (target : (n:ℝ)*π < ∫ t in a..b, √(q t)) :
    Nonempty (Modes q a b n true) := by
  rcases le_total 0 d with hd|hd
  · exact increasingModes ab cq dq pos hd target
  let r t := a+b-t
  have ra : r a = b := by unfold r; ring
  have rb : r b = a := by unfold r; ring
  have rr t : r (r t) = t := by unfold r; ring
  have mem t (ht : t ∈ Icc a b) : r t ∈ Icc a b := by
    unfold r; constructor <;> linarith [ht.1,ht.2]
  have dr t : HasDerivAt r (-1) t := (hasDerivAt_id' t).const_sub (a+b)
  have dq' t (ht : t ∈ Icc a b) : HasDerivAt (q ∘ r) (-d) t := by
    simpa using (dq _ (mem t ht)).comp (h:=r) t (dr t)
  have tar : (n:ℝ)*π < ∫ t in a..b, √((q ∘ r) t) := by
    change _ < ∫ t in a..b, (fun y => √(q y)) (a+b-t)
    rw [integral_comp_sub_left (fun y => √(q y)) (a+b),add_sub_cancel_right,add_sub_cancel_left]
    exact target
  obtain ⟨m⟩ := increasingModes ab (cq.comp (show Continuous r by unfold r; fun_prop))
    dq' (fun t ht => pos _ (mem t ht)) (neg_nonneg.mpr hd) tar
  let w (i : Fin n) : Wave q a b (m.E i) := {
    u := (m.w i).u ∘ r
    v := fun t => -(m.w i).v (r t)
    du := fun t ht => by simpa using ((m.w i).du _ (mem t ht)).comp (h:=r) t (dr t)
    dv := fun t ht => by
      convert (((m.w i).dv _ (mem t ht)).comp (h:=r) t (dr t)).neg using 1
      all_goals first | rfl | simp [Function.comp_def,rr] }
  refine ⟨⟨m.E,m.neg,m.inj,w,fun i => by simpa [w,ra] using m.right i,
    fun i => by simpa [w,rb] using m.left i,?_⟩⟩
  intro i
  obtain ⟨t,ht,l⟩ := m.live i
  exact ⟨r t,mem t ht,by simpa [w,rr] using l⟩

namespace Modes
variable {D : Bool} (m : Modes q a b n D)

def pair (i j : Fin n) (t : ℝ) :=
  (m.w i).v t*(m.w j).v t-q t*(m.w i).u t*(m.w j).u t

theorem green (ab : a < b) (cq : Continuous q) (i j : Fin n) :
    (∫ t in a..b, m.pair i j t) =
      m.E i * ∫ t in a..b, (m.w i).u t * (m.w j).u t := by
  have cp : ContinuousOn (m.pair i j) (Icc a b) :=
    ((m.w i).cv.mul (m.w j).cv).sub ((cq.continuousOn.mul (m.w i).cu).mul (m.w j).cu)
  have c : ContinuousOn (fun t => (m.w i).u t*(m.w j).u t) (Icc a b) := (m.w i).cu.mul (m.w j).cu
  have h t (ht : t ∈ Icc a b) : HasDerivAt (fun t => (m.w i).v t*(m.w j).u t)
      (m.pair i j t - m.E i*((m.w i).u t*(m.w j).u t)) t := by
    convert ((m.w i).dv t ht).mul ((m.w j).du t ht) using 1
    all_goals try rfl
    unfold pair
    ring
  have k := integral_eq_sub_of_hasDerivAt_of_le ab.le ((m.w i).cv.mul (m.w j).cu)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
    ((cp.intervalIntegrable_of_Icc ab.le).sub ((c.intervalIntegrable_of_Icc ab.le).const_mul (m.E i)))
  have ea : (m.w i).v a * (m.w j).u a = 0 := by
    cases D
    · exact mul_eq_zero_of_left (m.left i) _
    · exact mul_eq_zero_of_right _ (m.left j)
  have eb : (m.w i).v b * (m.w j).u b = 0 := by
    cases D
    · exact mul_eq_zero_of_left (m.right i) _
    · exact mul_eq_zero_of_right _ (m.right j)
  simp only [Pi.mul_apply] at k
  rw [intervalIntegral.integral_sub (cp.intervalIntegrable_of_Icc ab.le)
    ((c.intervalIntegrable_of_Icc ab.le).const_mul _),intervalIntegral.integral_const_mul,
    ea,eb,sub_zero] at k
  exact sub_eq_zero.mp k

theorem off (ab : a < b) (cq : Continuous q) {i j : Fin n} (ne : i ≠ j) :
    (∫ t in a..b, m.pair i j t) = 0 := by
  have k := m.green ab cq j i
  rw [show m.pair j i = m.pair i j by funext t; unfold pair; ring,
    show (fun t => (m.w j).u t*(m.w i).u t) = (fun t => (m.w i).u t*(m.w j).u t) by
      funext; ring] at k
  have z := (m.green ab cq i j).symm.trans k
  have e := sub_eq_zero.mpr z
  rw [← sub_mul] at e
  rw [m.green ab cq i j,(mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (m.inj.ne ne)),mul_zero]

theorem diag (ab : a < b) (cq : Continuous q) (i : Fin n) :
    (∫ t in a..b, m.pair i i t) < 0 := by
  rw [m.green ab cq]
  apply mul_neg_of_neg_of_pos (m.neg i)
  obtain ⟨t,ht,l⟩ := m.live i
  exact intervalIntegral.integral_pos ab ((m.w i).cu.mul (m.w i).cu)
    (fun _ _ => mul_self_nonneg _) ⟨t,ht,mul_self_pos.mpr l⟩

end Modes
end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.modes
#print axioms EccentricPolya.Shoot.Modes.green

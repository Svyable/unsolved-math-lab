import EccentricPolyaLayers
noncomputable section
namespace EccentricPolya.Shoot
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 2000000

variable {q : ℝ → ℝ} {n : ℕ} (m : Modes q 0 1 n false)

def mass (i : Fin n) := ∫ t in (0:ℝ)..1, m.U i t*m.U i t

theorem massPos (i : Fin n) : 0 < mass m i := by
  obtain ⟨t,ht,l⟩ := m.live i
  exact intervalIntegral.integral_pos zero_lt_one ((m.w i).cu.mul (m.w i).cu)
    (fun _ _ => mul_self_nonneg _) ⟨t,ht,mul_self_pos.mpr l⟩

theorem massOff (cq : Continuous q) {i j : Fin n} (ne : i ≠ j) :
    (∫ t in (0:ℝ)..1, m.U i t*m.U j t) = 0 := by
  have h := m.off zero_lt_one cq ne
  rw [m.green zero_lt_one cq] at h
  exact (mul_eq_zero.mp h).resolve_left (m.neg i).ne

theorem diagonal (f : Fin n → Fin n → ℝ → ℝ)
    (c : ∀ i j, ContinuousOn (f i j) (Icc 0 1))
    (off : ∀ i j, i ≠ j → (∫ t in (0:ℝ)..1, f i j t) = 0)
    (z : Fin n → ℝ) :
    (∫ t in (0:ℝ)..1, ∑ i, ∑ j, z i*z j*f i j t) =
      ∑ i, z i^2*(∫ t in (0:ℝ)..1, f i i t) := by
  let g i j t := z i*z j*f i j t
  have ig i j : IntervalIntegrable (g i j) volume 0 1 :=
    (continuousOn_const.mul (c i j)).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_finsetSum (f:=fun i t => ∑ j, g i j t)
    (fun i _ => sumInt _ (fun j _ => ig i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => ig i j),Finset.sum_eq_single i]
  · unfold g; rw [intervalIntegral.integral_const_mul,sq]
  · intro j _ ne
    unfold g; rw [intervalIntegral.integral_const_mul,off i j ne.symm,mul_zero]
  · simp

theorem normSlice (cq : Continuous q) (z : Fin n → ℝ) :
    (∫ t in (0:ℝ)..1, mix z m.U t^2) = ∑ i, z i^2 * mass m i := by
  have e t : mix z m.U t^2 = ∑ i, ∑ j, z i*z j*(m.U i t*m.U j t) := by
    unfold mix
    rw [sq,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  exact diagonal (fun i j t => m.U i t*m.U j t)
    (fun i j => (m.w i).cu.mul (m.w j).cu) (fun _ _ ne => massOff m cq ne) z

def row (w u p v : ℝ → ℝ) := ∫ t in (0:ℝ)..1, p t^2+v t^2-w t*u t^2

theorem mixC (z : Fin n → ℝ) :
    ContinuousOn (mix z m.U) (Icc 0 1) ∧ ContinuousOn (mix z m.V) (Icc 0 1) :=
  ⟨fun t ht => ((m.regular z).2 t ht).continuousAt.continuousWithinAt,(m.regular z).1⟩

theorem rowEq (cq : Continuous q) (z y : Fin n → ℝ) (r : ℝ) :
    row (fun t => q t+r) (mix z m.U) (mix y m.U) (mix z m.V) =
    ∑ i, mass m i*(y i^2-(r-m.E i)*z i^2) := by
  have cp i j : ContinuousOn (m.pair i j) (Icc 0 1) :=
    ((m.w i).cv.mul (m.w j).cv).sub ((cq.continuousOn.mul (m.w i).cu).mul (m.w j).cu)
  have eq : form q 0 1 (mix z m.U) (mix z m.V) =
      ∑ i, z i^2*(m.E i*mass m i) := by
    unfold form
    simp_rw [m.expansion]
    rw [diagonal m.pair cp (fun _ _ ne => m.off zero_lt_one cq ne)]
    simp_rw [m.green zero_lt_one cq]
    rfl
  have a := ((mixC m y).1.pow 2).intervalIntegrable_of_Icc zero_le_one (μ:=volume)
  have b := ((mixC m z).1.pow 2).intervalIntegrable_of_Icc zero_le_one (μ:=volume)
  have d := (((mixC m z).2.pow 2).sub (cq.continuousOn.mul
    ((mixC m z).1.pow 2))).intervalIntegrable_of_Icc zero_le_one (μ:=volume)
  change IntervalIntegrable (fun t => mix y m.U t^2) volume 0 1 at a
  change IntervalIntegrable (fun t => mix z m.U t^2) volume 0 1 at b
  change IntervalIntegrable (fun t => mix z m.V t^2-q t*mix z m.U t^2) volume 0 1 at d
  unfold row
  rw [show (fun t => mix y m.U t^2+mix z m.V t^2-(q t+r)*mix z m.U t^2) =
    (fun t => mix y m.U t^2+(mix z m.V t^2-q t*mix z m.U t^2)-r*mix z m.U t^2)
    by funext; ring,intervalIntegral.integral_sub (a.add d) (b.const_mul r),
    intervalIntegral.integral_add a d,intervalIntegral.integral_const_mul,
    normSlice m cq,normSlice m cq]
  unfold form at eq
  rw [eq,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.rowEq

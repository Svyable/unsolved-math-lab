import EccentricPolyaLogBounds
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot Filter Topology
set_option maxHeartbeats 3200000
variable {m n : ℕ} {x a b : ℝ}

def travel (x : ℝ) (m : ℕ) (a b : ℝ) := ∫ t in a..b, √(pot x m t)

theorem waves (xp : 0 < x) (ab : a < b) (pos : ∀ t ∈ Icc a b, 0 < pot x m t)
    (target : (n:ℝ)*π + 1/(exp a*x) < travel x m a b) :
    Nonempty (Modes (pot x m) a b n true) := by
  obtain ⟨s,fit,eqs⟩ := logScale ab.le pos
  have hi := (logBounds xp ab.le fit eqs).1
  have hits (i : Fin n) : ∃ E, E < 0 ∧
      (solve s ab.le 0 E).θ b = ((i.val:ℝ)+1)*π := by
    have le : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    apply shootLevel ab (by positivity)
    · linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) pi_pos.le,pi_pos]
    · exact (mul_le_mul_of_nonneg_right le pi_pos.le).trans_lt (by unfold travel at target; linarith only [target,hi])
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

theorem logPins (xp : 0 < x) (ab : a < b) (pos : ∀ t ∈ Icc a b, 0 < pot x m t) :
    ∃ T : Fin ⌈travel x m a b / π⌉₊ → ℝ, ∀ u v, Sobolev a b u v →
      (∀ i, u (T i) = 0) → 0 ≤ form (pot x m) a b u v := by
  obtain ⟨s,fit,eq⟩ := logScale ab.le pos
  let k := ⌈travel x m a b / π⌉₊
  have cap : travel x m a b ≤ k*π := (div_le_iff₀ pi_pos).mp (Nat.le_ceil _)
  obtain ⟨T,w⟩ := nodalPins ab (potC x m) fit (solve s ab.le (π/2) 0)
    (.inr rfl) k ((logBounds xp ab.le fit eq).2.trans (add_le_add_left cap _))
  refine ⟨T,fun u v h pin => ?_⟩
  simpa only [add_zero] using w u v h (by intro e; linarith [pi_pos]) pin

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.waves
#print axioms EccentricPolya.Disk.logPins

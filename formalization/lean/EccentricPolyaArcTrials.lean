import EccentricPolyaWideArc
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

open Shoot
/-- A single constant transverse wave. The longitudinal dimension
loss is one even if the frequency is exactly a threshold. -/
theorem straight {l L Y : ℝ} (lp : 0 < L) (yp : 0 < Y) :
    ∃ n : ℕ, HasSpace l (l+L) (fun _ _ => Y^2) n ∧ L*Y ≤ π*n+π := by
  let w : Wave (fun _ => Y^2) 0 1 (-Y^2) :=
    ⟨fun _ => 1,fun _ => 0,fun t _ => hasDerivAt_const t _,
      fun t _ => by simpa using hasDerivAt_const t (0:ℝ)⟩
  let m : Modes (fun _ => Y^2) 0 1 1 false :=
    ⟨fun _ => -Y^2,fun _ => neg_neg_of_pos (sq_pos_of_pos yp),
      fun i j _ => Subsingleton.elim i j,fun _ => w,fun _ => rfl,fun _ => rfl,
      fun _ => ⟨0,left_mem_Icc.mpr zero_le_one,one_ne_zero⟩⟩
  obtain ⟨n,h,le⟩ := separation l lp continuous_const m 0 0
  refine ⟨n,by simpa using h,?_⟩
  simpa [m,sqrt_sq yp.le,intervalIntegral.integral_const,smul_eq_mul] using le

namespace Coordinates
variable {d r x : ℝ} (c : Coordinates d r)

theorem angularTrials (thin : 1-r ≤ 1/8) (xp : 0 < x) :
    ∃ n : ℕ, c.Negative x n ∧ 14*x/13 ≤ π*((n:ℝ)+1) := by
  obtain ⟨start,len,finish⟩ := c.arcWindow
  have g : Chart c.a c.H x := ⟨c.ha,c.lt,c.hp,xp⟩
  obtain ⟨n,h,le⟩ := straight (l:=c.arcStart) len (c.floorPos xp)
  have localSpace := increase (le_add_of_nonneg_right len.le)
    continuousOn_const (weightC g _ _) (c.wideArc thin xp) h
  have j := glue start (lt_add_of_pos_right _ len)
    (emptySpace 0 c.arcStart (weight c.a c.H x)) localSpace
  have k := glue (add_pos start len) finish j
    (emptySpace _ _ (weight c.a c.H x))
  simp only [zero_add,add_zero] at k
  refine ⟨n,c.transfer xp k,?_⟩
  have eq : c.arcLength*c.floorSpeed x = 14*x/13 := by
    have hp := c.hp
    have ap := sub_pos.mpr c.lt
    unfold arcLength floorSpeed
    field_simp
    ring
  linarith only [le,eq]

end Coordinates
end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.Coordinates.angularTrials

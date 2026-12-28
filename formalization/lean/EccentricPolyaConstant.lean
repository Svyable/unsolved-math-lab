import EccentricPolyaVariational
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

namespace Coordinates
variable {d r x : ℝ} (c : Coordinates d r)

theorem constantMode (xp : 0 < x) : c.Negative x 1 := by
  refine ⟨Fin 1,inferInstance,by simp,fun z _ => z 0,fun z w k p => rfl,?_⟩
  intro z
  let U : Box.Field := fun _ _ => z 0
  let Z : Box.Field := fun _ _ => 0
  have cj : ContinuousOn c.jac.uncurry (strip 0 c.T) := by
    apply (weightC (x:=1) (a:=c.a) (H:=c.H) ⟨c.ha,c.lt,c.hp,one_pos⟩ 0 c.T).congr
    intro p hp
    simpa [jac,Function.uncurry] using
      (metric (x:=1) ⟨c.ha,c.lt,c.hp,one_pos⟩ c.sign p.1 p.2 hp.2).2.2.2
  have cm : ContinuousOn (Function.uncurry (fun y t => c.jac y t*U y t^2)) (strip 0 c.T) :=
    cj.mul (continuousOn_const (c:=z 0^2))
  refine ⟨U,Z,Z,fun _ _ => rfl,⟨fun _ _ => rfl,continuousOn_const,?_,?_,?_,
    aestronglyMeasurable_const,aestronglyMeasurable_const,?_,
    (continuousIntegral c.tp.le cm).intervalIntegrable_of_Icc c.tp.le⟩,?_⟩
  · intro t _; simp [Shoot.Sobolev,Z,U,continuousOn_const,intervalIntegrable_const]
  · intro y _; simp [Shoot.Sobolev,Z,U,continuousOn_const,intervalIntegrable_const]
  · intro y _; simp [Z,intervalIntegrable_const]
  · simp [Z,intervalIntegrable_const]
  intro nz
  have ne : z 0 ≠ 0 := fun e => nz (by funext i; rw [Subsingleton.elim i 0]; exact e)
  let F y t := weight c.a c.H x y t*z 0^2
  have cf : ContinuousOn F.uncurry (strip 0 c.T) :=
    (weightC (x:=x) (a:=c.a) (H:=c.H) ⟨c.ha,c.lt,c.hp,xp⟩ 0 c.T).mul continuousOn_const
  have pos y t : 0 < F y t := mul_pos
    (sq_pos_of_pos (mul_pos (mul_pos xp c.hp) (exp_pos _))) (sq_pos_of_ne_zero ne)
  have ip y (hy : y ∈ Icc 0 c.T) : 0 < ∫ t in (0:ℝ)..1, F y t :=
    intervalIntegral.integral_pos zero_lt_one (sectionC cf hy)
      (fun t _ => (pos _ _).le) ⟨0,left_mem_Icc.mpr zero_le_one,pos _ _⟩
  have p := intervalIntegral.integral_pos c.tp (continuousIntegral c.tp.le cf)
    (fun y hy => (ip y (Ioc_subset_Icc_self hy)).le) ⟨0,left_mem_Icc.mpr c.tp.le,ip 0 (left_mem_Icc.mpr c.tp.le)⟩
  rw [c.energyEq xp]
  simpa [energy,density,Shoot.row,U,Z,F,intervalIntegral.integral_neg] using neg_neg_of_pos p

end Coordinates
end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.Coordinates.constantMode

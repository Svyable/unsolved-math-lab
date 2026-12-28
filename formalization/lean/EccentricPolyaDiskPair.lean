import EccentricPolyaSharpCut
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot
set_option maxHeartbeats 3000000
variable {m n : ℕ} {x a b : ℝ}

variable {E : Type} [AddCommGroup E] [Module ℝ E]

structure Channel (E : Type) [AddCommGroup E] [Module ℝ E] (m : ℕ) where
  U : E →ₗ[ℝ] ℝ → ℝ
  V : E →ₗ[ℝ] ℝ → ℝ
  good : ∀ z, Radial (U z) (V z) ∧ IntervalIntegrable (angular m (U z)) volume 0 1

namespace Channel
variable (f : Channel E m)

def q (x : ℝ) (z : E) := action m x (f.U z) (f.V z)

def row (x : ℝ) (z : E) (s : ℝ) :=
  s*f.V z s^2 + angular m (f.U z) s - x^2*(s*f.U z s^2)

def cross (x : ℝ) (z w : E) (s : ℝ) :=
  s*f.V z s*f.V w s + (m:ℝ)^2*f.U z s*f.U w s/s - x^2*(s*f.U z s*f.U w s)

theorem rowInt (z : E) : IntervalIntegrable (f.row x z) volume 0 1 :=
  ((f.good z).1.kinetic.add (f.good z).2).sub ((f.good z).1.mass.const_mul _)

theorem rowEq (z : E) : (∫ s in (0:ℝ)..1, f.row x z s) = f.q x z := by
  unfold row q action
  rw [intervalIntegral.integral_sub ((f.good z).1.kinetic.add (f.good z).2)
    ((f.good z).1.mass.const_mul _),intervalIntegral.integral_add
    (f.good z).1.kinetic (f.good z).2,intervalIntegral.integral_const_mul]

theorem crossInt (z w : E) : IntervalIntegrable (f.cross x z w) volume 0 1 := by
  have e : f.cross x z w = fun s =>
      (f.row x (z+w) s - f.row x z s - f.row x w s)/2 := by
    funext s
    simp only [cross,row,angular,map_add,Pi.add_apply,div_eq_mul_inv]
    ring
  rw [e]
  exact (((f.rowInt _).sub (f.rowInt _)).sub (f.rowInt _)).div_const _

def pair (x : ℝ) (w : E) : E →ₗ[ℝ] ℝ where
  toFun z := ∫ s in (0:ℝ)..1, f.cross x z w s
  map_add' z u := by
    rw [← intervalIntegral.integral_add (f.crossInt _ _) (f.crossInt _ _)]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [cross,map_add,Pi.add_apply,div_eq_mul_inv]
    ring
  map_smul' a z := by
    simp only [RingHom.id_apply,smul_eq_mul,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [cross,map_smul,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring

theorem symm (z w : E) : f.pair x w z = f.pair x z w := by
  unfold pair
  apply intervalIntegral.integral_congr
  intro s _
  unfold cross
  ring

theorem diag (z : E) : f.pair x z z = f.q x z := by
  rw [← f.rowEq]
  apply intervalIntegral.integral_congr
  intro s _
  unfold cross row angular
  ring

theorem split (z w : E) (a : ℝ) (ortho : f.pair x w z = 0) :
    f.q x (a • z + w) = a^2*f.q x z + f.q x w := by
  simp only [← f.diag,map_add,map_smul,smul_eq_mul]
  rw [f.symm z (a • z + w),f.symm w (a • z + w)]
  simp only [map_add,map_smul,smul_eq_mul,ortho,← f.symm z w]
  ring

end Channel
end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.Channel.split

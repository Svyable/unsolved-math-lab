import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace NovelFreeVariants
/-- Two equal cube sums with all six positive-window witnesses distinct. -/
def SixCubeCollision (N H : ℤ) : Prop :=
  ∃ a b c d e f : ℤ,
    N ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    f ≤ N + H ∧ a ^ 3 + d ^ 3 + e ^ 3 = b ^ 3 + c ^ 3 + f ^ 3
def cubeParameter (u : ℤ) : ℤ := 126 * u + 127
def cubeBase (u : ℤ) : ℤ :=
  571536 * u ^ 3 + 1720656 * u ^ 2 + 1726152 * u + 577028
theorem cubic_collision_family (u : ℤ) (hu : 0 ≤ u) :
    u < cubeBase u ∧ 0 < cubeBase u ∧
    (6 * cubeParameter u) ^ 3 ≤ 767 * cubeBase u ∧
    SixCubeCollision (cubeBase u) (6 * cubeParameter u) := by
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu 3
  have hbase : u < cubeBase u := by
    unfold cubeBase
    nlinarith only [hu, hu2, hu3]
  have hpos : 0 < cubeBase u := lt_of_le_of_lt hu hbase
  have hscale : (6 * cubeParameter u) ^ 3 ≤ 767 * cubeBase u := by
    unfold cubeParameter cubeBase
    nlinarith only [hu, hu2, hu3]
  refine ⟨hbase, hpos, hscale, ?_⟩
  let N := cubeBase u
  let t := cubeParameter u
  have ht : 127 ≤ t := by
    dsimp [t, cubeParameter]
    linarith only [hu]
  refine ⟨N + 1, N + t, N + 2*t, N + 4*t - 5,
    N + 5*t + 4, N + 6*t, ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, ?_⟩
  dsimp [N, t, cubeBase, cubeParameter]
  ring
theorem cubic_collisions_above (B : ℤ) (hB : 0 ≤ B) :
    ∃ N H : ℤ, B < N ∧ 0 < N ∧ 0 < H ∧
      H ^ 3 ≤ 767 * N ∧ SixCubeCollision N H := by
  obtain ⟨hBN, hN, hscale, hcollision⟩ := cubic_collision_family B hB
  refine ⟨cubeBase B, 6 * cubeParameter B, hBN, hN, ?_, hscale, hcollision⟩
  dsimp [cubeParameter]
  omega
#print axioms cubic_collision_family
#print axioms cubic_collisions_above
end NovelFreeVariants

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace NovelFreeVariants
/-- Distinct sorted triples in [N,N+H]; repeated entries within a triple are allowed. -/
def ThreeCubeCollision (N H : ℤ) : Prop :=
  ∃ a b c d e f : ℤ,
    N ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ N + H ∧
    N ≤ d ∧ d ≤ e ∧ e ≤ f ∧ f ≤ N + H ∧
    (a ≠ d ∨ b ≠ e ∨ c ≠ f) ∧
    a ^ 3 + b ^ 3 + c ^ 3 = d ^ 3 + e ^ 3 + f ^ 3
def sharpCubeBase (u : ℤ) : ℤ := 2*u^3 + 12*u^2 + 21*u + 10
/-- Unbounded collision bases with exact scale defect H³ = 32N + 24H. -/
theorem sharp_cubic_collision_family (u : ℤ) (hu : 0 ≤ u) :
    u < sharpCubeBase u ∧ 0 < sharpCubeBase u ∧
    (4*(u+2))^3 = 32*sharpCubeBase u + 24*(4*(u+2)) ∧
    ThreeCubeCollision (sharpCubeBase u) (4*(u+2)) := by
  have hu2 : 0 ≤ u^2 := sq_nonneg u
  have hu3 : 0 ≤ u^3 := pow_nonneg hu 3
  have hbase : u < sharpCubeBase u := by
    unfold sharpCubeBase
    nlinarith only [hu, hu2, hu3]
  have hpos : 0 < sharpCubeBase u := lt_of_le_of_lt hu hbase
  refine ⟨hbase, hpos, ?_, ?_⟩
  · unfold sharpCubeBase
    ring
  · let N := sharpCubeBase u
    let t := u + 2
    have ht : 2 ≤ t := by dsimp [t]; omega
    refine ⟨N+t, N+t, N+4*t, N, N+3*t-1, N+3*t+1, ?_⟩
    refine ⟨by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega,
      Or.inl (by omega), ?_⟩
    dsimp [N, t, sharpCubeBase]
    ring
#print axioms sharp_cubic_collision_family
end NovelFreeVariants

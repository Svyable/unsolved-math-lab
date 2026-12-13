import ChebyshevDistinct
import ChebyshevGap

namespace NovelFreeVariants

/-- A rational approximation to the sharp constant, with six distinct bases
and an arbitrary lower bound on the location of the interval. -/
theorem cubic_collision_sharp_upper (k B : ℤ) (hk : 0 < k) (hB : 0 ≤ B) :
    ∃ N H : ℤ, B < N ∧ 0 < N ∧ 0 < H ∧
      SixCubeCollision N H ∧ k * H^3 ≤ (32*k+1)*N := by
  let u : ℤ := 256*k+B+1
  have hu : 0 ≤ u := by dsimp [u]; omega
  have hBu : B ≤ u := by dsimp [u]; omega
  have hku : 256*k ≤ u+1 := by dsimp [u]; omega
  have hu2 : 0 ≤ u^2 := pow_nonneg hu 2
  have hu3 : 0 ≤ u^3 := pow_nonneg hu 3
  have hu4 : 0 ≤ u^4 := pow_nonneg hu 4
  have hu5 : 0 ≤ u^5 := pow_nonneg hu 5
  have hdef : distinctCubeDefect u ≤ 4096*(u+1)^4 := by
    unfold distinctCubeDefect
    nlinarith only [hu, hu2, hu3, hu4]
  have hbase : 16*(u+1)^6 ≤ distinctCubeBase u := by
    unfold distinctCubeBase
    nlinarith only [hu, hu2, hu3, hu4, hu5]
  have hsq : 0 ≤ u*(u+1) := mul_nonneg hu (by omega)
  have hcoeff : 4096*k ≤ 16*(u+1)^2 := by
    nlinarith only [hsq, hku]
  have hbudget : k * distinctCubeDefect u ≤ distinctCubeBase u := by
    calc
      k * distinctCubeDefect u ≤ k * (4096*(u+1)^4) :=
        mul_le_mul_of_nonneg_left hdef (le_of_lt hk)
      _ = (4096*k)*(u+1)^4 := by ring
      _ ≤ (16*(u+1)^2)*(u+1)^4 :=
        mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (by omega) 4)
      _ = 16*(u+1)^6 := by ring
      _ ≤ distinctCubeBase u := hbase
  obtain ⟨huN, hN, hH, hwidth, _, hc⟩ :=
    chebyshev_distinct_collision_family u hu
  refine ⟨distinctCubeBase u, distinctCubeWidth u, by omega, hN, hH, hc, ?_⟩
  calc
    k * distinctCubeWidth u ^ 3 =
        32*k*distinctCubeBase u+k*distinctCubeDefect u := by
      rw [hwidth]
      ring
    _ ≤ (32*k+1)*distinctCubeBase u := by
      nlinarith only [hbudget]

/-- Exact arithmetic form of the sharp local cube-width threshold.
The lower bound allows repeated entries. The upper witness has six
pairwise distinct bases. The two bounds therefore establish the same
sharp leading constant under either convention. -/
theorem sharp_local_cube_threshold :
    (∀ N H : ℤ, 27680 ≤ N → ThreeCubeCollision N H → 32*N ≤ H^3) ∧
    (∀ k B : ℤ, 0 < k → 0 ≤ B →
      ∃ N H : ℤ, B < N ∧ 0 < N ∧ 0 < H ∧
        SixCubeCollision N H ∧ k*H^3 ≤ (32*k+1)*N) := by
  exact ⟨cubic_collision_eventual_lower, cubic_collision_sharp_upper⟩

#print axioms cubic_collision_sharp_upper
#print axioms sharp_local_cube_threshold

end NovelFreeVariants

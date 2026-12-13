import CubicCollision

/-!
# Six distinct bases attaining the sharp cubic leading constant

For every integer u ≥ 0 the displayed six positive bases lie in [N, N + H]
and split into two triples with equal cube sums.  Their exact width defect is

  H^3 - 32 N = 256 u^4 + 1536 u^3 + 3488 u^2 + 3552 u + 1272.

Thus the written polynomial asymptotic is H^3/N → 32 as u → +∞.
The limit itself is not formalized in this file.  No claim of bibliographic
novelty is made: generalized Prouhet–Tarry–Escott parametrizations and the
limiting Chebyshev configuration both have substantial prior literature.
-/

namespace NovelFreeVariants

def distinctCubeBase (u : ℤ) : ℤ :=
  16 * u ^ 6 + 144 * u ^ 5 + 508 * u ^ 4 + 888 * u ^ 3 +
    794 * u ^ 2 + 330 * u + 46

def distinctCubeWidth (u : ℤ) : ℤ :=
  8 * u ^ 2 + 24 * u + 14

def distinctCubeDefect (u : ℤ) : ℤ :=
  256 * u ^ 4 + 1536 * u ^ 3 + 3488 * u ^ 2 + 3552 * u + 1272

/-- The difference from the leading constant 32 is a degree-four polynomial,
whereas the base is degree six. -/
theorem distinct_cubic_width_defect (u : ℤ) :
    distinctCubeWidth u ^ 3 =
      32 * distinctCubeBase u + distinctCubeDefect u := by
  unfold distinctCubeWidth distinctCubeBase distinctCubeDefect
  ring

/-- Explicit six-distinct collision family, including positivity, unboundedness,
the exact defect, and the uniform finite bound H^3 ≤ 60 N. -/
theorem chebyshev_distinct_collision_family (u : ℤ) (hu : 0 ≤ u) :
    u < distinctCubeBase u ∧
    0 < distinctCubeBase u ∧
    0 < distinctCubeWidth u ∧
    distinctCubeWidth u ^ 3 =
      32 * distinctCubeBase u + distinctCubeDefect u ∧
    distinctCubeWidth u ^ 3 ≤ 60 * distinctCubeBase u ∧
    SixCubeCollision (distinctCubeBase u) (distinctCubeWidth u) := by
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu 3
  have hu4 : 0 ≤ u ^ 4 := pow_nonneg hu 4
  have hu5 : 0 ≤ u ^ 5 := pow_nonneg hu 5
  have hu6 : 0 ≤ u ^ 6 := pow_nonneg hu 6
  have hbase : u < distinctCubeBase u := by
    unfold distinctCubeBase
    nlinarith only [hu, hu2, hu3, hu4, hu5, hu6]
  have hpos : 0 < distinctCubeBase u := lt_of_le_of_lt hu hbase
  have hwidth : 0 < distinctCubeWidth u := by
    unfold distinctCubeWidth
    nlinarith only [hu, hu2]
  have hscale : distinctCubeWidth u ^ 3 ≤ 60 * distinctCubeBase u := by
    rw [distinct_cubic_width_defect]
    unfold distinctCubeBase distinctCubeDefect
    nlinarith only [hu, hu2, hu3, hu4, hu5, hu6]
  refine ⟨hbase, hpos, hwidth, distinct_cubic_width_defect u, hscale, ?_⟩
  let N := distinctCubeBase u
  refine ⟨N, N + (2*u^2 + 6*u + 2), N + (2*u^2 + 6*u + 4),
    N + (6*u^2 + 16*u + 7), N + (6*u^2 + 20*u + 13),
    N + distinctCubeWidth u, ?_⟩
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, le_rfl, ?_⟩
  · nlinarith only [hu, hu2]
  · omega
  · nlinarith only [hu, hu2]
  · nlinarith only [hu]
  · unfold distinctCubeWidth
    nlinarith only [hu, hu2]
  · dsimp [N, distinctCubeBase, distinctCubeWidth]
    ring

/-- The six-distinct family exceeds every prescribed nonnegative lower bound. -/
theorem chebyshev_distinct_collisions_above (B : ℤ) (hB : 0 ≤ B) :
    ∃ N H : ℤ, B < N ∧ 0 < N ∧ 0 < H ∧
      H ^ 3 ≤ 60 * N ∧ SixCubeCollision N H := by
  obtain ⟨hBN, hN, hH, _hdefect, hscale, hcollision⟩ :=
    chebyshev_distinct_collision_family B hB
  exact ⟨distinctCubeBase B, distinctCubeWidth B,
    hBN, hN, hH, hscale, hcollision⟩

/-- First six-distinct witness: both cube sums equal 451592. -/
theorem distinct_cubic_first_witness :
    SixCubeCollision 46 14 ∧
    (48 : ℤ) ^ 3 + 50 ^ 3 + 60 ^ 3 = 451592 ∧
    (46 : ℤ) ^ 3 + 53 ^ 3 + 59 ^ 3 = 451592 := by
  have h := (chebyshev_distinct_collision_family 0 (by omega)).2.2.2.2.2
  norm_num [distinctCubeBase, distinctCubeWidth] at h ⊢
  exact h

#print axioms distinct_cubic_width_defect
#print axioms chebyshev_distinct_collision_family
#print axioms chebyshev_distinct_collisions_above
#print axioms distinct_cubic_first_witness

end NovelFreeVariants

import CubeStability

namespace NovelFreeVariants

def refinedCubeWidth (u : ℤ) : ℤ := 16*u^2+56*u+41

def refinedCubeBase (u : ℤ) : ℤ :=
  128*u^6+1344*u^5+5672*u^4+12264*u^3+14278*u^2+8470*u+1999

/-- A different six-distinct family halves the former quadratic defect
coefficient. The exact correction is 2H²+39H-8. -/
theorem refined_cube_defect (u : ℤ) :
    refinedCubeWidth u ^ 3 =
      32*refinedCubeBase u+2*refinedCubeWidth u ^ 2+39*refinedCubeWidth u-8 := by
  unfold refinedCubeBase refinedCubeWidth
  ring

theorem refined_cube_family (u : ℤ) (hu : 0 ≤ u) :
    u < refinedCubeBase u ∧ 0 < refinedCubeBase u ∧
    u < refinedCubeWidth u ∧ 0 < refinedCubeWidth u ∧
    SixCubeCollision (refinedCubeBase u) (refinedCubeWidth u) := by
  have hu2 : 0 ≤ u^2 := sq_nonneg u
  have hu3 : 0 ≤ u^3 := pow_nonneg hu 3
  have hu4 : 0 ≤ u^4 := pow_nonneg hu 4
  have hu5 : 0 ≤ u^5 := pow_nonneg hu 5
  have hu6 : 0 ≤ u^6 := pow_nonneg hu 6
  have hN : u < refinedCubeBase u := by
    unfold refinedCubeBase
    nlinarith only [hu,hu2,hu3,hu4,hu5,hu6]
  have hH : u < refinedCubeWidth u := by
    unfold refinedCubeWidth
    nlinarith only [hu,hu2]
  refine ⟨hN,lt_of_le_of_lt hu hN,hH,lt_of_le_of_lt hu hH,?_⟩
  let N := refinedCubeBase u
  refine ⟨N,N+(4*u^2+14*u+9),N+(4*u^2+14*u+11),
    N+(12*u^2+40*u+27),N+(12*u^2+44*u+34),N+refinedCubeWidth u,?_⟩
  refine ⟨le_rfl,?_,?_,?_,?_,?_,le_rfl,?_⟩
  · nlinarith only [hu,hu2]
  · omega
  · nlinarith only [hu,hu2]
  · nlinarith only [hu]
  · unfold refinedCubeWidth
    nlinarith only [hu,hu2]
  · dsimp [N,refinedCubeBase,refinedCubeWidth]
    ring

theorem refined_cube_quadratic_upper (k B : ℤ) (hk : 0 < k) (hB : 0 ≤ B) :
    ∃ N H : ℤ, B < N ∧ 0 < N ∧ 0 < H ∧ SixCubeCollision N H ∧
      k*(H^3-32*N) ≤ (2*k+1)*H^2 := by
  let u : ℤ := 39*k+B
  have hu : 0 ≤ u := by dsimp [u]; omega
  have huB : B ≤ u := by dsimp [u]; omega
  have huk : 39*k ≤ u := by dsimp [u]; omega
  obtain ⟨hN,hNp,hH,hHp,hc⟩ := refined_cube_family u hu
  have hm := mul_nonneg
    (show 0 ≤ refinedCubeWidth u-39*k by omega) (le_of_lt hHp)
  refine ⟨refinedCubeBase u,refinedCubeWidth u,by omega,hNp,hHp,hc,?_⟩
  rw [refined_cube_defect]
  nlinarith only [hm,hk]

theorem refined_cube_first_witness :
    SixCubeCollision 1999 41 ∧
    (41:ℤ)^3-32*1999=2*41^2+39*41-8 := by
  have h := (refined_cube_family 0 (by omega)).2.2.2.2
  norm_num [refinedCubeBase,refinedCubeWidth] at h
  exact ⟨h,by norm_num⟩

#print axioms refined_cube_defect
#print axioms refined_cube_family
#print axioms refined_cube_quadratic_upper
#print axioms refined_cube_first_witness

end NovelFreeVariants

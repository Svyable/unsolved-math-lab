import SharpThreshold

namespace NovelFreeVariants

/-- The signed second-moment difference of two triples of offsets. -/
def cubeSecondGap (a b c d e f : ℤ) : ℤ :=
  a^2+b^2+c^2-(d^2+e^2+f^2)

/-- Half the Chebyshev slack at the positive and negative extrema. -/
def cubeUpperLoss (H x : ℤ) : ℤ := (H-x)*(4*x-H)^2

def cubeLowerLoss (H x : ℤ) : ℤ := x*(4*x-3*H)^2

def cubeShapeLoss (H a b c d e f : ℤ) : ℤ :=
  cubeUpperLoss H a+cubeUpperLoss H b+cubeUpperLoss H c+
  cubeLowerLoss H d+cubeLowerLoss H e+cubeLowerLoss H f

theorem cube_upper_loss_nonneg (H x : ℤ) (hx : x ≤ H) :
    0 ≤ cubeUpperLoss H x := by
  unfold cubeUpperLoss
  exact mul_nonneg (by omega) (sq_nonneg _)

theorem cube_lower_loss_nonneg (H x : ℤ) (hx : 0 ≤ x) :
    0 ≤ cubeLowerLoss H x := by
  unfold cubeLowerLoss
  exact mul_nonneg hx (sq_nonneg _)

theorem cube_shape_loss_nonneg (H a b c d e f : ℤ)
    (ha : a ≤ H) (hb : b ≤ H) (hc : c ≤ H)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 ≤ cubeShapeLoss H a b c d e f := by
  unfold cubeShapeLoss
  linarith only [cube_upper_loss_nonneg H a ha, cube_upper_loss_nonneg H b hb,
    cube_upper_loss_nonneg H c hc, cube_lower_loss_nonneg H d hd,
    cube_lower_loss_nonneg H e he, cube_lower_loss_nonneg H f hf]

/-- The complete slack is an exact signed moment identity, not an estimate. -/
theorem cube_shape_loss_identity (N H a b c d e f : ℤ)
    (hs : a+b+c = d+e+f)
    (hcollision : (N+a)^3+(N+b)^3+(N+c)^3 = (N+d)^3+(N+e)^3+(N+f)^3) :
    2*cubeShapeLoss H a b c d e f =
      6*H^3+(96*N+48*H)*cubeSecondGap a b c d e f := by
  unfold cubeShapeLoss cubeUpperLoss cubeLowerLoss cubeSecondGap
  linear_combination -32*hcollision + (96*N^2-18*H^2)*hs

/-- An explicit finite regime in which the first moment must freeze. -/
theorem cube_near_extremal_freeze (N H : ℤ)
    (hN : 110656 ≤ N) (hH : 0 ≤ H) (hw : H^3 < 64*N) :
    3*N*H^2+H^3 < N^2 := by
  by_contra hn
  have hlarge : N^2 ≤ 3*N*H^2+H^3 := by omega
  have hNlt : N < 3*H^2+64 := by
    by_contra hnot
    have hm : 0 ≤ N*(N-(3*H^2+64)) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [hlarge, hw, hm]
  have hbound : H^3 < 192*H^2+4096 := by
    linarith only [hw, hNlt]
  by_cases hsmall : H ≤ 192
  · have hm : 0 ≤ (192-H)*(192+H) := mul_nonneg (by omega) (by omega)
    have hsq : H^2 ≤ 36864 := by nlinarith only [hm]
    nlinarith only [hNlt, hsq, hN]
  · have h193 : 193 ≤ H := by omega
    have hm : 0 ≤ (H-193)*(H+193) := mul_nonneg (by omega) (by omega)
    have hsq : 37249 ≤ H^2 := by nlinarith only [hm]
    have hm3 : 0 ≤ H^2*(H-193) := mul_nonneg (sq_nonneg H) (by omega)
    nlinarith only [hbound, hsq, hm3]

/-- Near the sharp scale, the second moment is forced into the first
nonzero even shell. In the appropriate orientation, the exact excess
is the sum of six nonnegative shape losses. No moment premise is assumed. -/
theorem near_extremal_cube_structure (N H a b c d e f : ℤ)
    (hN : 110656 ≤ N) (hw : H^3 < 64*N)
    (ha : 0 ≤ a ∧ a ≤ H) (hb : 0 ≤ b ∧ b ≤ H) (hc : 0 ≤ c ∧ c ≤ H)
    (hd : 0 ≤ d ∧ d ≤ H) (he : 0 ≤ e ∧ e ≤ H) (hf : 0 ≤ f ∧ f ≤ H)
    (hab : a ≤ b) (hbc : b ≤ c) (hde : d ≤ e) (hef : e ≤ f)
    (hne : a ≠ d ∨ b ≠ e ∨ c ≠ f)
    (hcollision : (N+a)^3+(N+b)^3+(N+c)^3 = (N+d)^3+(N+e)^3+(N+f)^3) :
    a+b+c = d+e+f ∧
    32*N+16*H ≤ H^3 ∧
    ((cubeSecondGap a b c d e f = -2 ∧
      cubeShapeLoss H a b c d e f = 3*(H^3-32*N-16*H)) ∨
     (cubeSecondGap a b c d e f = 2 ∧
      cubeShapeLoss H d e f a b c = 3*(H^3-32*N-16*H))) := by
  have hH : 0 ≤ H := le_trans ha.1 ha.2
  have hN0 : 0 ≤ N := by omega
  have hscale := cube_near_extremal_freeze N H hN hH hw
  have hs := cubic_offset_sum_freeze N H a b c d e f
    hN0 ha hb hc hd he hf hscale hcollision
  have hgap := cubic_collision_width_gap N H a b c d e f
    hN0 ha hb hc hd he hf hab hbc hde hef hne hscale hcollision
  let D := cubeSecondGap a b c d e f
  have hDne : D ≠ 0 := by
    intro hzero
    have hsq : a^2+b^2+c^2 = d^2+e^2+f^2 := by
      dsimp [D, cubeSecondGap] at hzero
      omega
    have hcu : a^3+b^3+c^3 = d^3+e^3+f^3 := by
      linear_combination hcollision - 3*N^2*hs - 3*N*hsq
    obtain ⟨had, hbe, hcf⟩ := three_moments_sorted_unique a b c d e f
      hab hbc hde hef hs hsq hcu
    rcases hne with hh | hh | hh <;> contradiction
  have hpar : D % 2 = 0 := by
    dsimp [D, cubeSecondGap]
    have hma := square_mod_two a
    have hmb := square_mod_two b
    have hmc := square_mod_two c
    have hmd := square_mod_two d
    have hme := square_mod_two e
    have hmf := square_mod_two f
    omega
  have hL := cube_shape_loss_nonneg H a b c d e f ha.2 hb.2 hc.2 hd.1 he.1 hf.1
  have hR := cube_shape_loss_nonneg H d e f a b c hd.2 he.2 hf.2 ha.1 hb.1 hc.1
  have hI : 2*cubeShapeLoss H a b c d e f = 6*H^3+(96*N+48*H)*D :=
    cube_shape_loss_identity N H a b c d e f hs hcollision
  have hJ : 2*cubeShapeLoss H d e f a b c = 6*H^3-(96*N+48*H)*D := by
    have hh := cube_shape_loss_identity N H d e f a b c hs.symm hcollision.symm
    dsimp [D, cubeSecondGap] at hh ⊢
    nlinarith only [hh]
  have hcoef : 0 ≤ 96*N+48*H := by omega
  have hcases : D = -2 ∨ D = 2 := by
    by_contra hn
    have hsplit : D ≤ -4 ∨ 4 ≤ D := by omega
    rcases hsplit with hneg | hpos
    · have hm : 0 ≤ (96*N+48*H)*(-D-4) :=
        mul_nonneg hcoef (by omega)
      nlinarith only [hI, hL, hw, hH, hm]
    · have hm : 0 ≤ (96*N+48*H)*(D-4) :=
        mul_nonneg hcoef (by omega)
      nlinarith only [hJ, hR, hw, hH, hm]
  refine ⟨hs, hgap, ?_⟩
  rcases hcases with hneg | hpos
  · left
    refine ⟨hneg, ?_⟩
    rw [hneg] at hI
    nlinarith only [hI]
  · right
    refine ⟨hpos, ?_⟩
    rw [hpos] at hJ
    nlinarith only [hJ]

/-- For a small product, either the linear distance or the squared
distance is small. The integer formulation avoids a root or limit API. -/
theorem cube_loss_proximity (H q x y : ℤ) (hH : 0 ≤ H)
    (hsmall : q^3*x*y^2 < H^3) :
    q*x < H ∨ (-H < q*y ∧ q*y < H) := by
  by_contra hn
  have hx : H ≤ q*x := by omega
  have hy : q*y ≤ -H ∨ H ≤ q*y := by omega
  have hsq : H^2 ≤ (q*y)^2 := by
    rcases hy with hneg | hpos
    · have hm : 0 ≤ (-q*y-H)*(-q*y+H) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith only [hm]
    · have hm : 0 ≤ (q*y-H)*(q*y+H) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith only [hm]
  have hp := mul_le_mul hx hsq (sq_nonneg H) (le_trans hH hx)
  nlinarith only [hp, hsmall]

/-- The positive-side shape alternatives: near H or near H/4. -/
theorem cube_upper_loss_proximity (H q x : ℤ) (hH : 0 ≤ H)
    (hsmall : q^3*cubeUpperLoss H x < H^3) :
    q*(H-x) < H ∨ (-H < q*(4*x-H) ∧ q*(4*x-H) < H) := by
  apply cube_loss_proximity H q (H-x) (4*x-H) hH
  unfold cubeUpperLoss at hsmall
  nlinarith only [hsmall]

/-- The negative-side shape alternatives: near zero or near 3H/4. -/
theorem cube_lower_loss_proximity (H q x : ℤ) (hH : 0 ≤ H)
    (hsmall : q^3*cubeLowerLoss H x < H^3) :
    q*x < H ∨ (-H < q*(4*x-3*H) ∧ q*(4*x-3*H) < H) := by
  apply cube_loss_proximity H q x (4*x-3*H) hH
  unfold cubeLowerLoss at hsmall
  nlinarith only [hsmall]

#print axioms cube_upper_loss_nonneg
#print axioms cube_lower_loss_nonneg
#print axioms cube_shape_loss_nonneg
#print axioms cube_shape_loss_identity
#print axioms cube_near_extremal_freeze
#print axioms near_extremal_cube_structure
#print axioms cube_loss_proximity
#print axioms cube_upper_loss_proximity
#print axioms cube_lower_loss_proximity

end NovelFreeVariants

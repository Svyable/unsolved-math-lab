import CubeOccupancy
import RefinedCubeFamily

namespace NovelFreeVariants

/-- A wider class than the six-disjoint witness convention: both triples
are strictly increasing and different, but may share a base. -/
def StrictThreeCubeCollision (N H : ℤ) : Prop :=
  ∃ a b c d e f : ℤ, N≤a ∧ a<b ∧ b<c ∧ c≤N+H ∧
    N≤d ∧ d<e ∧ e<f ∧ f≤N+H ∧
    (a≠d ∨ b≠e ∨ c≠f) ∧ a^3+b^3+c^3=d^3+e^3+f^3

theorem strict_cube_to_three (N H : ℤ) (h : StrictThreeCubeCollision N H) :
    ThreeCubeCollision N H := by
  obtain ⟨a,b,c,d,e,f,ha,hab,hbc,hc,hd,hde,hef,hf,hne,hcol⟩ := h
  exact ⟨a,b,c,d,e,f,ha,le_of_lt hab,le_of_lt hbc,hc,hd,le_of_lt hde,le_of_lt hef,hf,hne,hcol⟩

theorem six_cube_to_strict (N H : ℤ) (h : SixCubeCollision N H) :
    StrictThreeCubeCollision N H := by
  obtain ⟨a,b,c,d,e,f,ha,hab,hbc,hcd,hde,hef,hf,hcol⟩ := h
  exact ⟨b,c,f,a,d,e,by omega,hbc,by omega,hf,ha,by omega,hde,by omega,Or.inl (by omega),hcol.symm⟩

theorem cube_loss_endpoint_zero (H x y : ℤ) (hH : 0 < H)
    (hx : 0 ≤ x) (hy : 5*H ≤ 2*y) (hl : x*y^2 < 6*H^2) :
    x=0 := by
  by_contra hn
  have h1 := mul_nonneg (show 0 ≤ x-1 by omega) (sq_nonneg y)
  have h2 := mul_nonneg (show 0 ≤ 2*y-5*H by omega)
    (show 0 ≤ 2*y+5*H by omega)
  nlinarith only [h1,h2,hl,sq_nonneg H]

theorem cube_positive_square_gap_four_impossible (x y : ℤ)
    (hx : 0 < x) (hy : 0 < y) (hg : y^2-x^2=4) : False := by
  have hxy : x<y := by
    by_contra hn
    have ht := mul_nonneg (show 0 ≤ x-y by omega) (show 0 ≤ x+y by omega)
    nlinarith only [ht,hg]
  by_cases he : y=x+1
  · rw [he] at hg
    have ht : 2*x=3 := by nlinarith only [hg]
    omega
  · have ht := mul_nonneg (show 0 ≤ y-x-2 by omega)
      (show 0 ≤ x+y by omega)
    have hh : 4 ≤ x+y := by omega
    nlinarith only [ht,hh,hg]

theorem cube_scaled_offset_close (H k x : ℤ) (hH : 0 < H) (hk : 0 < k)
    (hscale : 12*k^2 ≤ H) (hx : x^2 < 12*H) :
    -H < k*x ∧ k*x < H := by
  have hkk : 0 < k^2 := by nlinarith only [mul_pos hk hk]
  have h1 := mul_lt_mul_of_pos_left hx hkk
  have h2 := mul_nonneg (show 0 ≤ H-12*k^2 by omega) (le_of_lt hH)
  have hsq : (k*x)^2 < H^2 := by nlinarith only [h1,h2]
  constructor
  · by_contra hn
    have ht := mul_nonneg (show 0 ≤ -k*x-H by omega)
      (show 0 ≤ -k*x+H by omega)
    nlinarith only [ht,hsq]
  · by_contra hn
    have ht := mul_nonneg (show 0 ≤ k*x-H by omega)
      (show 0 ≤ k*x+H by omega)
    nlinarith only [ht,hsq]

/-- Once the oriented slack is below 6H², strict interior pairs
force a nonzero even imbalance and hence a quadratic loss. -/
set_option maxHeartbeats 4000000 in
theorem cube_oriented_quadratic_lower (H k a b c d e f : ℤ)
    (hk : 0 < k) (hH : 1572865 ≤ H) (hscale : 12*k^2 ≤ H)
    (ha : 0 ≤ a ∧ a ≤ H) (hb : 0 ≤ b ∧ b ≤ H) (hc : 0 ≤ c ∧ c ≤ H)
    (hd : 0 ≤ d ∧ d ≤ H) (he : 0 ≤ e ∧ e ≤ H) (hf : 0 ≤ f ∧ f ≤ H)
    (hab : a<b) (hbc : b<c) (hde : d<e) (hef : e<f)
    (hs : a+b+c=d+e+f) (hgap : cubeSecondGap a b c d e f = -2)
    (hsmall : cubeShapeLoss H a b c d e f < 6*H^2) :
    3*(2*k-1)*H^2 ≤ k*cubeShapeLoss H a b c d e f+48*k*H := by
  have hHp : 0 < H := by omega
  have hHs : 0 < H^2 := by nlinarith only [mul_pos hHp hHp]
  have hprod := mul_pos (show 0 < H-1572864 by omega) hHs
  have hocc : 64^3*cubeShapeLoss H a b c d e f < H^3 := by
    nlinarith only [hprod,hsmall]
  obtain ⟨hca,hcb,hcc,hcd,hce,hcf⟩ := cube_extremal_occupancy H a b c d e f
    (by omega) ha hb hc hd he hf (le_of_lt hab) (le_of_lt hbc)
    (le_of_lt hde) (le_of_lt hef) hs hgap hocc
  unfold cubeClose at hca hcb hcc hcd hce hcf
  have hLa := cube_upper_loss_nonneg H a ha.2
  have hLb := cube_upper_loss_nonneg H b hb.2
  have hLc := cube_upper_loss_nonneg H c hc.2
  have hLd := cube_lower_loss_nonneg H d hd.1
  have hLe := cube_lower_loss_nonneg H e he.1
  have hLf := cube_lower_loss_nonneg H f hf.1
  have hsmall' := hsmall
  unfold cubeShapeLoss at hsmall'
  have hcLoss : cubeUpperLoss H c < 6*H^2 := by
    linarith only [hsmall',hLa,hLb,hLd,hLe,hLf]
  have hdLoss : cubeLowerLoss H d < 6*H^2 := by
    linarith only [hsmall',hLa,hLb,hLc,hLe,hLf]
  have hcz := cube_loss_endpoint_zero H (H-c) (4*c-H) hHp
    (by omega) (by nlinarith only [hcc.1,hHp]) (by
      unfold cubeUpperLoss at hcLoss
      exact hcLoss)
  have hdz := cube_loss_endpoint_zero H d (3*H-4*d) hHp hd.1
    (by nlinarith only [hcd.2,hHp]) (by
      unfold cubeLowerLoss at hdLoss
      nlinarith only [hdLoss])
  have hcH : c=H := by omega
  have hd0 : d=0 := hdz
  let S : ℤ := (4*a-H)^2+(4*b-H)^2+(4*e-3*H)^2+(4*f-3*H)^2
  have hHalfa := mul_nonneg (show 0 ≤ 2*(H-a)-H by nlinarith only [hca.2,hHp]) (sq_nonneg (4*a-H))
  have hHalfb := mul_nonneg (show 0 ≤ 2*(H-b)-H by nlinarith only [hcb.2,hHp]) (sq_nonneg (4*b-H))
  have hHalfe := mul_nonneg (show 0 ≤ 2*(e)-H by nlinarith only [hce.1,hHp]) (sq_nonneg (4*e-3*H))
  have hHalff := mul_nonneg (show 0 ≤ 2*(f)-H by nlinarith only [hcf.1,hHp]) (sq_nonneg (4*f-3*H))
  have hSL : H*S ≤ 2*cubeShapeLoss H a b c d e f := by
    dsimp [S]
    unfold cubeShapeLoss cubeUpperLoss cubeLowerLoss
    unfold cubeUpperLoss at hLc
    unfold cubeLowerLoss at hLd
    nlinarith only [hHalfa,hHalfb,hHalfe,hHalff,hLc,hLd]
  have hSupper : S < 12*H := by
    by_contra hn
    have ht := mul_nonneg (show 0 ≤ S-12*H by omega) (le_of_lt hHp)
    nlinarith only [hSL,hsmall,ht]
  have hSqa : (4*a-H)^2 < 12*H := by
    have ht : (4*a-H)^2 ≤ S := by
      dsimp [S]
      nlinarith only [sq_nonneg (4*b-H), sq_nonneg (4*e-3*H), sq_nonneg (4*f-3*H)]
    exact lt_of_le_of_lt ht hSupper
  have hScaleda := cube_scaled_offset_close H k (4*a-H) hHp hk hscale hSqa
  have hSqb : (4*b-H)^2 < 12*H := by
    have ht : (4*b-H)^2 ≤ S := by
      dsimp [S]
      nlinarith only [sq_nonneg (4*a-H), sq_nonneg (4*e-3*H), sq_nonneg (4*f-3*H)]
    exact lt_of_le_of_lt ht hSupper
  have hScaledb := cube_scaled_offset_close H k (4*b-H) hHp hk hscale hSqb
  have hSqe : (4*e-3*H)^2 < 12*H := by
    have ht : (4*e-3*H)^2 ≤ S := by
      dsimp [S]
      nlinarith only [sq_nonneg (4*a-H), sq_nonneg (4*b-H), sq_nonneg (4*f-3*H)]
    exact lt_of_le_of_lt ht hSupper
  have hScalede := cube_scaled_offset_close H k (4*e-3*H) hHp hk hscale hSqe
  have hSqf : (4*f-3*H)^2 < 12*H := by
    have ht : (4*f-3*H)^2 ≤ S := by
      dsimp [S]
      nlinarith only [sq_nonneg (4*a-H), sq_nonneg (4*b-H), sq_nonneg (4*e-3*H)]
    exact lt_of_le_of_lt ht hSupper
  have hScaledf := cube_scaled_offset_close H k (4*f-3*H) hHp hk hscale hSqf
  let T : ℤ := 4*(a+b)-2*H
  rw [hcH,hd0] at hs
  unfold cubeSecondGap at hgap
  rw [hcH,hd0] at hgap
  have hTne : T≠0 := by
    intro hz
    have hx : 2*(a+b)=H := by dsimp [T] at hz; omega
    have hy : 2*(e+f)=3*H := by omega
    have hx2 := congrArg (fun z : ℤ => z^2) hx
    have hy2 := congrArg (fun z : ℤ => z^2) hy
    have hg : (f-e)^2-(b-a)^2=4 := by nlinarith only [hx2,hy2,hgap]
    exact cube_positive_square_gap_four_impossible (b-a) (f-e) (by omega) (by omega) hg
  have hTpar : T%2=0 := by dsimp [T]; omega
  have hident : (4*a-H)^2+(4*b-H)^2-(4*e-3*H)^2-(4*f-3*H)^2 =
      4*H*T-32 := by
    dsimp [T]
    linear_combination 16*hgap - 24*H*hs
  have hSmin : 8*H-32 ≤ S := by
    have hcases : T ≤ -2 ∨ 2 ≤ T := by omega
    dsimp [S]
    rcases hcases with hneg | hpos
    · have ht := mul_nonneg (show 0 ≤ -T-2 by omega) (le_of_lt hHp)
      nlinarith only [ht,hident,sq_nonneg (4*a-H),sq_nonneg (4*b-H)]
    · have ht := mul_nonneg (show 0 ≤ T-2 by omega) (le_of_lt hHp)
      nlinarith only [ht,hident,sq_nonneg (4*e-3*H),sq_nonneg (4*f-3*H)]
  have hBiga := mul_nonneg (show 0 ≤ 4*k*(H-a)-(3*k-1)*H by nlinarith only [hScaleda.2]) (sq_nonneg (4*a-H))
  have hBigb := mul_nonneg (show 0 ≤ 4*k*(H-b)-(3*k-1)*H by nlinarith only [hScaledb.2]) (sq_nonneg (4*b-H))
  have hBige := mul_nonneg (show 0 ≤ 4*k*(e)-(3*k-1)*H by nlinarith only [hScalede.1]) (sq_nonneg (4*e-3*H))
  have hBigf := mul_nonneg (show 0 ≤ 4*k*(f)-(3*k-1)*H by nlinarith only [hScaledf.1]) (sq_nonneg (4*f-3*H))
  have hLcK := mul_nonneg (show 0 ≤ 4*k by omega) hLc
  have hLdK := mul_nonneg (show 0 ≤ 4*k by omega) hLd
  have hbig : (3*k-1)*H*S ≤ 4*k*cubeShapeLoss H a b c d e f := by
    dsimp [S]
    unfold cubeShapeLoss cubeUpperLoss cubeLowerLoss
    unfold cubeUpperLoss at hLcK
    unfold cubeLowerLoss at hLdK
    nlinarith only [hBiga,hBigb,hBige,hBigf,hLcK,hLdK]
  have hcoef := mul_nonneg (show 0 ≤ 3*k-1 by omega) (le_of_lt hHp)
  have hmul := mul_le_mul_of_nonneg_left hSmin hcoef
  nlinarith only [hbig,hmul,sq_nonneg H,mul_nonneg (le_of_lt hk) (le_of_lt hHp),hHp]

set_option maxHeartbeats 4000000 in
theorem strict_cube_quadratic_lower (N H k : ℤ) (hk : 0 < k)
    (hN : 110656 ≤ N) (hH : 1572865 ≤ H) (hscale : 12*k^2 ≤ H)
    (h : StrictThreeCubeCollision N H) :
    (2*k-1)*H^2 ≤ k*(H^3-32*N) := by
  by_cases hw : 2*H^2 ≤ H^3-32*N
  · have hm := mul_le_mul_of_nonneg_left hw (le_of_lt hk)
    nlinarith only [hm,sq_nonneg H]
  have hlt : H^3-32*N < 2*H^2 := by omega
  have hprod := mul_nonneg (show 0 ≤ H-4 by omega) (sq_nonneg H)
  have hwidth : H^3 < 64*N := by nlinarith only [hprod,hlt]
  obtain ⟨a,b,c,d,e,f,ha,hab,hbc,hc,hd,hde,hef,hf,hne,hcol⟩ := h
  have hcollision : (N+(a-N))^3+(N+(b-N))^3+(N+(c-N))^3 =
      (N+(d-N))^3+(N+(e-N))^3+(N+(f-N))^3 := by
    convert hcol using 1 <;> ring
  have hnontriv : a-N≠d-N ∨ b-N≠e-N ∨ c-N≠f-N := by omega
  obtain ⟨hs,_,hcases⟩ := near_extremal_cube_structure N H (a-N) (b-N) (c-N) (d-N) (e-N) (f-N)
    hN hwidth (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hnontriv hcollision
  rcases hcases with ⟨hg,hL⟩ | ⟨hg,hL⟩
  · have hLoss : cubeShapeLoss H (a-N) (b-N) (c-N) (d-N) (e-N) (f-N) < 6*H^2 := by
      nlinarith only [hL,hlt,hH]
    have hr := cube_oriented_quadratic_lower H k (a-N) (b-N) (c-N) (d-N) (e-N) (f-N)
      hk hH hscale (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs hg hLoss
    have hm := congrArg (fun z : ℤ => k*z) hL
    nlinarith only [hr,hm]
  · have hgap : cubeSecondGap (d-N) (e-N) (f-N) (a-N) (b-N) (c-N) = -2 := by
      unfold cubeSecondGap at hg ⊢
      omega
    have hLoss : cubeShapeLoss H (d-N) (e-N) (f-N) (a-N) (b-N) (c-N) < 6*H^2 := by
      nlinarith only [hL,hlt,hH]
    have hr := cube_oriented_quadratic_lower H k (d-N) (e-N) (f-N) (a-N) (b-N) (c-N)
      hk hH hscale (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs.symm hgap hLoss
    have hm := congrArg (fun z : ℤ => k*z) hL
    nlinarith only [hr,hm]

/-- Uniform eventual lower coefficient for all strictly increasing
nontrivial triple collisions, not just the explicit interleaving. -/
theorem strict_cube_quadratic_eventual (k : ℤ) (hk : 0 < k) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ N H : ℤ, M ≤ N → StrictThreeCubeCollision N H →
      (2*k-1)*H^2 ≤ k*(H^3-32*N) := by
  let T : ℤ := 1572865+12*k^2
  have hT : 0 ≤ T := by dsimp [T]; nlinarith only [sq_nonneg k]
  have hTc : 0 ≤ T^3 := pow_nonneg hT 3
  refine ⟨T^3+110656,by omega,?_⟩
  intro N H hM hc
  have hN : 110656 ≤ N := by omega
  have hH0 : 0 ≤ H := by
    obtain ⟨a,b,c,d,e,f,ha,hab,hbc,hc,hd,hde,hef,hf,hne,hcol⟩ := hc
    omega
  have hlower := cubic_collision_eventual_lower N H (by omega) (strict_cube_to_three N H hc)
  have hHT : T ≤ H := by
    by_contra hn
    have hp := mul_nonneg (show 0 ≤ T-H by omega)
      (show 0 ≤ T^2+T*H+H^2 by
        nlinarith only [sq_nonneg T,sq_nonneg H,mul_nonneg hT hH0])
    nlinarith only [hp,hlower,hM,hTc]
  dsimp [T] at hHT
  exact strict_cube_quadratic_lower N H k hk hN
    (by nlinarith only [hHT,sq_nonneg k]) (by omega) hc

/-- Exact rational formulation of sharp quadratic correction 2.
Lower class includes all six-distinct collisions; upper witnesses have
all six distinct. No real-valued limit or premise about moments. -/
theorem distinct_cube_second_order_threshold :
    (∀ k : ℤ, 0 < k → ∃ M : ℤ, 0 ≤ M ∧ ∀ N H : ℤ,
      M ≤ N → StrictThreeCubeCollision N H → (2*k-1)*H^2 ≤ k*(H^3-32*N)) ∧
    (∀ k B : ℤ, 0 < k → 0 ≤ B → ∃ N H : ℤ, B < N ∧ 0 < N ∧
      0 < H ∧ SixCubeCollision N H ∧ k*(H^3-32*N) ≤ (2*k+1)*H^2) := by
  exact ⟨strict_cube_quadratic_eventual,refined_cube_quadratic_upper⟩

#print axioms strict_cube_to_three
#print axioms six_cube_to_strict
#print axioms cube_loss_endpoint_zero
#print axioms cube_positive_square_gap_four_impossible
#print axioms cube_scaled_offset_close
#print axioms cube_oriented_quadratic_lower
#print axioms strict_cube_quadratic_lower
#print axioms strict_cube_quadratic_eventual
#print axioms distinct_cube_second_order_threshold

end NovelFreeVariants

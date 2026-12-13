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

/-- Exact lower bounds in the oriented low-loss sector. -/
set_option maxHeartbeats 4000000 in
theorem cube_oriented_exact_bounds (N H a b c d e f : ℤ)
    (hH : 1572865 ≤ H)
    (ha : 0 ≤ a ∧ a ≤ H) (hb : 0 ≤ b ∧ b ≤ H) (hc : 0 ≤ c ∧ c ≤ H)
    (hd : 0 ≤ d ∧ d ≤ H) (he : 0 ≤ e ∧ e ≤ H) (hf : 0 ≤ f ∧ f ≤ H)
    (hab : a≤b) (hbc : b≤c) (hde : d≤e) (hef : e≤f)
    (hs : a+b+c=d+e+f) (hgap : cubeSecondGap a b c d e f = -2)
    (hL : cubeShapeLoss H a b c d e f = 3*(H^3-32*N-16*H))
    (hsmall : cubeShapeLoss H a b c d e f < 6*H^2) :
    24*H ≤ H^3-32*N ∧
      (a<b → e<f → 2*H^2+11*H+8 ≤ H^3-32*N) := by
  have hHp : 0 < H := by omega
  have hHs : 0 < H^2 := by nlinarith only [mul_pos hHp hHp]
  have hprod := mul_pos (show 0 < H-1572864 by omega) hHs
  have hocc : 64^3*cubeShapeLoss H a b c d e f < H^3 := by
    nlinarith only [hprod,hsmall]
  obtain ⟨hca,hcb,hcc,hcd,_hce,_hcf⟩ := cube_extremal_occupancy H a b c d e f
    (by omega) ha hb hc hd he hf hab hbc hde hef hs hgap hocc
  unfold cubeClose at hca hcb hcc hcd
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
  let t : ℤ := 2*(a+b)-H
  let U : ℤ := b-a
  let V : ℤ := f-e
  have htlo : -H < 16*t := by
    dsimp [t]
    nlinarith only [hca.1,hcb.1]
  have hthi : 16*t < H := by
    dsimp [t]
    nlinarith only [hca.2,hcb.2]
  have hU0 : 0≤U := by dsimp [U]; omega
  have hV0 : 0≤V := by dsimp [V]; omega
  rw [hcH,hd0] at hs
  unfold cubeSecondGap at hgap
  rw [hcH,hd0] at hgap
  have hm : U^2-V^2=H*t-4 := by
    dsimp [U,V,t]
    linear_combination 2*hgap-(a+b+H+e+f)*hs
  have hloss : cubeShapeLoss H a b c d e f =
      3*(H*t^2+2*H*U^2+2*H*V^2-2*t*U^2+2*t*V^2) := by
    rw [hcH,hd0]
    unfold cubeShapeLoss cubeUpperLoss cubeLowerLoss
    dsimp [t,U,V]
    linear_combination
      (-H^2+4*H*(a+b)+8*H*(e+f)-4*(a+b)^2-4*(a+b)*(e+f)
        -16*(e^2-e*f+f^2))*hs
  have hdef : H^3-32*N =
      16*H+H*t^2+2*H*U^2+2*H*V^2-2*t*U^2+2*t*V^2 := by
    nlinarith only [hloss,hL]
  have hp : H^3-32*N = 2*H^2*t-H*t^2+4*H*V^2+8*H+8*t := by
    linear_combination hdef+(2*H-2*t)*hm
  have hn : H^3-32*N = -2*H^2*t-H*t^2+4*H*U^2+24*H+8*t := by
    linear_combination hdef-(2*H+2*t)*hm
  have hH9 : 9*H ≤ H^2 := by
    have hh := mul_nonneg (show 0≤H-9 by omega) (le_of_lt hHp)
    nlinarith only [hh]
  by_cases htz : t=0
  · have hg : V^2-U^2=4 := by
      rw [htz] at hm
      nlinarith only [hm]
    have hn' : H^3-32*N=4*H*U^2+24*H := by
      rw [htz] at hn
      nlinarith only [hn]
    refine ⟨?_,?_⟩
    · nlinarith only [hn',mul_nonneg (le_of_lt hHp) (sq_nonneg U)]
    · intro hab' hef'
      have hUp : 0<U := by dsimp [U]; omega
      have hVp : 0<V := by dsimp [V]; omega
      exact (cube_positive_square_gap_four_impossible U V hUp hVp hg).elim
  · by_cases htpos : 0<t
    · have hterm : 2*H^2-H ≤ 2*H^2*t-H*t^2 := by
        have hh := mul_nonneg (mul_nonneg (le_of_lt hHp) (show 0≤t-1 by omega))
          (show 0≤2*H-t-1 by omega)
        nlinarith only [hh]
      refine ⟨?_,?_⟩
      · nlinarith only [hp,hterm,hH9,htpos,
          mul_nonneg (le_of_lt hHp) (sq_nonneg V)]
      · intro _hab' hef'
        have hV1 : 1≤V := by dsimp [V]; omega
        have hv := mul_nonneg (le_of_lt hHp)
          (mul_nonneg (show 0≤V-1 by omega) (show 0≤V+1 by omega))
        have ht1 : 1≤t := by omega
        nlinarith only [hp,hterm,hv,ht1]
    · have htneg : t≤-1 := by omega
      have hterm : 2*H^2-H ≤ -2*H^2*t-H*t^2 := by
        have hh := mul_nonneg (mul_nonneg (le_of_lt hHp) (show 0≤-t-1 by omega))
          (show 0≤2*H+t-1 by omega)
        nlinarith only [hh]
      have ht8 : -H ≤ 8*t := by omega
      refine ⟨?_,?_⟩
      · nlinarith only [hn,hterm,hH9,ht8,
          mul_nonneg (le_of_lt hHp) (sq_nonneg U)]
      · intro hab' _hef'
        have hU1 : 1≤U := by dsimp [U]; omega
        have hu := mul_nonneg (le_of_lt hHp)
          (mul_nonneg (show 0≤U-1 by omega) (show 0≤U+1 by omega))
        nlinarith only [hn,hterm,ht8,hu,hH]

/-- Both exact bounds without a moment or geometry premise. -/
set_option maxHeartbeats 4000000 in
theorem cube_exact_offset_bounds (N H a b c d e f : ℤ)
    (hN : 110656≤N) (hH : 1572865≤H)
    (ha : 0≤a ∧ a≤H) (hb : 0≤b ∧ b≤H) (hc : 0≤c ∧ c≤H)
    (hd : 0≤d ∧ d≤H) (he : 0≤e ∧ e≤H) (hf : 0≤f ∧ f≤H)
    (hab : a≤b) (hbc : b≤c) (hde : d≤e) (hef : e≤f)
    (hne : a≠d ∨ b≠e ∨ c≠f)
    (hcol : (N+a)^3+(N+b)^3+(N+c)^3=(N+d)^3+(N+e)^3+(N+f)^3) :
    24*H≤H^3-32*N ∧
      (a<b → b<c → d<e → e<f → 2*H^2+11*H+8≤H^3-32*N) := by
  have hHp : 0<H := by omega
  have h8 : 8*H≤H^2 := by
    have hh := mul_nonneg (show 0≤H-8 by omega) (le_of_lt hHp)
    nlinarith only [hh]
  by_cases hbig : 2*H^2+11*H+8≤H^3-32*N
  · exact ⟨by nlinarith only [hbig,h8,hHp],fun _ _ _ _ => hbig⟩
  have hlt : H^3-32*N<2*H^2+11*H+8 := by omega
  have hcub := mul_nonneg (show 0≤H-8 by omega) (sq_nonneg H)
  have hwidth : H^3<64*N := by nlinarith only [hcub,h8,hlt,hH]
  obtain ⟨hs,_,hcases⟩ := near_extremal_cube_structure N H a b c d e f
    hN hwidth ha hb hc hd he hf hab hbc hde hef hne hcol
  rcases hcases with ⟨hg,hL⟩ | ⟨hg,hL⟩
  · have hloss : cubeShapeLoss H a b c d e f < 6*H^2 := by
      nlinarith only [hL,hlt,hH]
    obtain ⟨hl,hr⟩ := cube_oriented_exact_bounds N H a b c d e f
      hH ha hb hc hd he hf hab hbc hde hef hs hg hL hloss
    exact ⟨hl,fun ha' _ _ hf' => hr ha' hf'⟩
  · have hg' : cubeSecondGap d e f a b c = -2 := by
      unfold cubeSecondGap at hg ⊢
      omega
    have hloss : cubeShapeLoss H d e f a b c < 6*H^2 := by
      nlinarith only [hL,hlt,hH]
    obtain ⟨hl,hr⟩ := cube_oriented_exact_bounds N H d e f a b c
      hH hd he hf ha hb hc hde hef hab hbc hs.symm hg' hL hloss
    exact ⟨hl,fun _ hb' hd' _ => hr hd' hb'⟩

theorem cube_exact_width_cutoff (N H : ℤ)
    (hN : 1000000000000000000≤N) (h : ThreeCubeCollision N H) :
    1572865≤H := by
  have hH0 : 0≤H := by
    obtain ⟨a,b,c,d,e,f,ha,hab,hbc,hc,hd,hde,hef,hf,hne,hcol⟩ := h
    omega
  have hlower := cubic_collision_eventual_lower N H (by omega) h
  by_contra hn
  have hp := mul_nonneg (show 0≤(1572865:ℤ)-H by omega)
    (show 0≤(1572865:ℤ)^2+1572865*H+H^2 by
      nlinarith only [sq_nonneg H,hH0])
  nlinarith only [hp,hlower,hN]

theorem cube_exact_repeated_lower (N H : ℤ)
    (hN : 1000000000000000000≤N) (h : ThreeCubeCollision N H) :
    24*H≤H^3-32*N := by
  have hH := cube_exact_width_cutoff N H hN h
  obtain ⟨a,b,c,d,e,f,ha,hab,hbc,hc,hd,hde,hef,hf,hne,hcol⟩ := h
  have hcollision : (N+(a-N))^3+(N+(b-N))^3+(N+(c-N))^3 =
      (N+(d-N))^3+(N+(e-N))^3+(N+(f-N))^3 := by
    convert hcol using 1 <;> ring
  have hnontriv : a-N≠d-N ∨ b-N≠e-N ∨ c-N≠f-N := by omega
  exact (cube_exact_offset_bounds N H (a-N) (b-N) (c-N) (d-N) (e-N) (f-N)
    (by omega) hH (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hnontriv hcollision).1

theorem cube_exact_strict_lower (N H : ℤ)
    (hN : 1000000000000000000≤N) (h : StrictThreeCubeCollision N H) :
    2*H^2+11*H+8≤H^3-32*N := by
  have hH := cube_exact_width_cutoff N H hN (strict_cube_to_three N H h)
  obtain ⟨a,b,c,d,e,f,ha,hab,hbc,hc,hd,hde,hef,hf,hne,hcol⟩ := h
  have hcollision : (N+(a-N))^3+(N+(b-N))^3+(N+(c-N))^3 =
      (N+(d-N))^3+(N+(e-N))^3+(N+(f-N))^3 := by
    convert hcol using 1 <;> ring
  have hnontriv : a-N≠d-N ∨ b-N≠e-N ∨ c-N≠f-N := by omega
  exact (cube_exact_offset_bounds N H (a-N) (b-N) (c-N) (d-N) (e-N) (f-N)
    (by omega) hH (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hnontriv hcollision).2
      (by omega) (by omega) (by omega) (by omega)

def exactDistinctWidth (u : ℤ) : ℤ := 16*u^2+32*u+19

def exactDistinctBase (u : ℤ) : ℤ :=
  128*u^6+768*u^5+1976*u^4+2784*u^3+2258*u^2+996*u+185

theorem exact_distinct_defect (u : ℤ) :
    exactDistinctWidth u ^ 3-32*exactDistinctBase u =
      2*exactDistinctWidth u ^ 2+11*exactDistinctWidth u+8 := by
  unfold exactDistinctWidth exactDistinctBase
  ring

theorem exact_distinct_family (u : ℤ) (hu : 0≤u) :
    u<exactDistinctBase u ∧ 0<exactDistinctBase u ∧
      0<exactDistinctWidth u ∧ SixCubeCollision (exactDistinctBase u) (exactDistinctWidth u) := by
  have hu2 : 0≤u^2 := sq_nonneg u
  have hu3 : 0≤u^3 := pow_nonneg hu 3
  have hu4 : 0≤u^4 := pow_nonneg hu 4
  have hu5 : 0≤u^5 := pow_nonneg hu 5
  have hu6 : 0≤u^6 := pow_nonneg hu 6
  have hN : u<exactDistinctBase u := by
    unfold exactDistinctBase
    nlinarith only [hu,hu2,hu3,hu4,hu5,hu6]
  have hH : 0<exactDistinctWidth u := by
    unfold exactDistinctWidth
    nlinarith only [hu,hu2]
  refine ⟨hN,lt_of_le_of_lt hu hN,hH,?_⟩
  let N := exactDistinctBase u
  refine ⟨N,N+(4*u^2+6*u+3),N+(4*u^2+10*u+7),
    N+(12*u^2+24*u+14),N+(12*u^2+24*u+15),N+exactDistinctWidth u,?_⟩
  refine ⟨le_rfl,?_,?_,?_,?_,?_,le_rfl,?_⟩
  · nlinarith only [hu,hu2]
  · nlinarith only [hu]
  · nlinarith only [hu,hu2]
  · omega
  · unfold exactDistinctWidth
    nlinarith only [hu,hu2]
  · dsimp [N,exactDistinctBase,exactDistinctWidth]
    ring

theorem exact_distinct_first_witness :
    SixCubeCollision 185 19 ∧
    (19:ℤ)^3-32*185=2*19^2+11*19+8 := by
  have h := (exact_distinct_family 0 (by omega)).2.2.2
  norm_num [exactDistinctBase,exactDistinctWidth] at h
  exact ⟨h,by norm_num⟩

/-- Sharp finite bounds and equality at arbitrarily large bases. -/
theorem sharp_exact_cube_threshold :
    (∀ N H : ℤ, 1000000000000000000≤N → ThreeCubeCollision N H →
      24*H≤H^3-32*N) ∧
    (∀ N H : ℤ, 1000000000000000000≤N → StrictThreeCubeCollision N H →
      2*H^2+11*H+8≤H^3-32*N) ∧
    (∀ B : ℤ, 0≤B → ∃ N H : ℤ, B<N ∧ 0<N ∧ 0<H ∧
      ThreeCubeCollision N H ∧ H^3-32*N=24*H) ∧
    (∀ B : ℤ, 0≤B → ∃ N H : ℤ, B<N ∧ 0<N ∧ 0<H ∧
      SixCubeCollision N H ∧ H^3-32*N=2*H^2+11*H+8) := by
  refine ⟨cube_exact_repeated_lower,cube_exact_strict_lower,?_,?_⟩
  · intro B hB
    obtain ⟨hBN,hN,hid,hcol⟩ := sharp_cubic_collision_family B hB
    exact ⟨sharpCubeBase B,4*(B+2),hBN,hN,by omega,hcol,by omega⟩
  · intro B hB
    obtain ⟨hBN,hN,hH,hcol⟩ := exact_distinct_family B hB
    exact ⟨exactDistinctBase B,exactDistinctWidth B,hBN,hN,hH,hcol,exact_distinct_defect B⟩

#print axioms strict_cube_to_three
#print axioms six_cube_to_strict
#print axioms cube_loss_endpoint_zero
#print axioms cube_positive_square_gap_four_impossible
#print axioms cube_oriented_exact_bounds
#print axioms cube_exact_offset_bounds
#print axioms cube_exact_width_cutoff
#print axioms cube_exact_repeated_lower
#print axioms cube_exact_strict_lower
#print axioms exact_distinct_defect
#print axioms exact_distinct_family
#print axioms exact_distinct_first_witness
#print axioms sharp_exact_cube_threshold

end NovelFreeVariants

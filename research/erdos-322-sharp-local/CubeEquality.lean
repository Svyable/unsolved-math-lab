import CubeSecondOrder

namespace NovelFreeVariants

def CubeRepeatedShape (H a b c d e f : ℤ) : Prop :=
  ∃ m : ℤ, 0<m ∧ H=4*m ∧ a=m ∧ b=m ∧ c=H ∧ d=0 ∧ e=3*m-1 ∧ f=3*m+1

def CubeDistinctShape (H a b c d e f : ℤ) : Prop :=
  ∃ m : ℤ, 0<m ∧ H=4*m^2+3 ∧ a=m^2-m+1 ∧ b=m^2+m+1 ∧ c=H ∧ d=0 ∧
    e=3*m^2+2 ∧ f=3*m^2+3

set_option maxHeartbeats 4000000 in
theorem cube_oriented_equality_shapes (N H a b c d e f : ℤ)
    (hH : 1572865 ≤ H)
    (ha : 0 ≤ a ∧ a ≤ H) (hb : 0 ≤ b ∧ b ≤ H) (hc : 0 ≤ c ∧ c ≤ H)
    (hd : 0 ≤ d ∧ d ≤ H) (he : 0 ≤ e ∧ e ≤ H) (hf : 0 ≤ f ∧ f ≤ H)
    (hab : a≤b) (hbc : b≤c) (hde : d≤e) (hef : e≤f)
    (hs : a+b+c=d+e+f) (hgap : cubeSecondGap a b c d e f = -2)
    (hL : cubeShapeLoss H a b c d e f = 3*(H^3-32*N-16*H))
    (hsmall : cubeShapeLoss H a b c d e f < 6*H^2) :
    (H^3-32*N=24*H → CubeRepeatedShape H a b c d e f) ∧
      (a<b → e<f → H^3-32*N=2*H^2+11*H+8 → CubeDistinctShape H a b c d e f) := by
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
  have hpositive (h : 1≤t) : 2*H^2-H ≤ 2*H^2*t-H*t^2 := by
    have hh := mul_nonneg (mul_nonneg (le_of_lt hHp) (show 0≤t-1 by omega))
      (show 0≤2*H-t-1 by omega)
    nlinarith only [hh]
  have hnegative (h : t≤-1) : 2*H^2-H ≤ -2*H^2*t-H*t^2 := by
    have hh := mul_nonneg (mul_nonneg (le_of_lt hHp) (show 0≤-t-1 by omega))
      (show 0≤2*H+t-1 by omega)
    nlinarith only [hh]
  have ht8 : -H≤8*t := by omega
  constructor
  · intro heq
    have ht0 : t=0 := by
      by_contra hne
      rcases (show t≤-1 ∨ 1≤t by omega) with htneg | htpos
      · have hh := hnegative htneg
        nlinarith only [hn,hh,heq,hH9,ht8,hHp,mul_nonneg (le_of_lt hHp) (sq_nonneg U)]
      · have hh := hpositive htpos
        nlinarith only [hp,hh,heq,hH9,htpos,hHp,mul_nonneg (le_of_lt hHp) (sq_nonneg V)]
    have hUeq : U=0 := by
      rw [ht0] at hn
      have hz : H*U^2=0 := by nlinarith only [hn,heq]
      rcases mul_eq_zero.mp hz with hzH | hzU
      · omega
      · rw [pow_two] at hzU
        rcases mul_eq_zero.mp hzU with h | h <;> exact h
    have hVeq : V=2 := by
      rw [ht0,hUeq] at hm
      have hz : (V-2)*(V+2)=0 := by nlinarith only [hm]
      rcases mul_eq_zero.mp hz with h | h <;> omega
    dsimp [t] at ht0
    dsimp [U] at hUeq
    dsimp [V] at hVeq
    exact ⟨a,by omega,by omega,rfl,by omega,hcH,hd0,by omega,by omega⟩
  · intro hab' hef' heq
    have hUp : 0<U := by dsimp [U]; omega
    have hVp : 0<V := by dsimp [V]; omega
    have hV1 : 1≤V := by omega
    have hU1 : 1≤U := by omega
    have hVs := mul_nonneg (le_of_lt hHp)
      (mul_nonneg (show 0≤V-1 by omega) (show 0≤V+1 by omega))
    have hUs := mul_nonneg (le_of_lt hHp)
      (mul_nonneg (show 0≤U-1 by omega) (show 0≤U+1 by omega))
    have htpos : 0<t := by
      by_contra hnot
      by_cases hz : t=0
      · have hg : V^2-U^2=4 := by rw [hz] at hm; nlinarith only [hm]
        exact cube_positive_square_gap_four_impossible U V hUp hVp hg
      · have hh := hnegative (by omega)
        nlinarith only [hn,hh,ht8,hUs,hH,heq]
    have ht1 : t=1 := by
      by_contra hnot
      have ht2 : 2≤t := by omega
      have hh := mul_pos (mul_pos hHp (show 0<t-1 by omega))
        (show 0<2*H-t-1 by omega)
      nlinarith only [hp,hh,hVs,ht2,heq]
    have hVeq : V=1 := by
      rw [ht1] at hp
      have hz : H*(V^2-1)=0 := by nlinarith only [hp,heq]
      rcases mul_eq_zero.mp hz with hzH | hzV
      · omega
      · have hh : (V-1)*(V+1)=0 := by nlinarith only [hzV]
        rcases mul_eq_zero.mp hh with h | h <;> omega
    have htlin : 2*(a+b)=H+1 := by dsimp [t] at ht1; omega
    have hVlin : f=e+1 := by dsimp [V] at hVeq; omega
    have hfour : 4*e=3*H-1 := by omega
    let m : ℤ := U/2
    have hUlin : U=2*m := by dsimp [m,U]; omega
    have hmpos : 0<m := by omega
    have hHs : H=4*m^2+3 := by
      rw [ht1,hVeq,hUlin] at hm
      nlinarith only [hm]
    have hdiff : b-a=2*m := hUlin
    refine ⟨m,hmpos,hHs,?_,?_,hcH,hd0,?_,?_⟩
    · nlinarith only [htlin,hdiff,hHs]
    · nlinarith only [htlin,hdiff,hHs]
    · nlinarith only [hfour,hHs]
    · nlinarith only [hfour,hVlin,hHs]

set_option maxHeartbeats 4000000 in
/-- At either sharp bound the actual sorted offset triples are forced,
up to exchange of the two triples. No moment assumption. -/
theorem cube_equality_shapes (N H a b c d e f : ℤ)
    (hN : 110656≤N) (hH : 1572865≤H)
    (ha : 0≤a ∧ a≤H) (hb : 0≤b ∧ b≤H) (hc : 0≤c ∧ c≤H)
    (hd : 0≤d ∧ d≤H) (he : 0≤e ∧ e≤H) (hf : 0≤f ∧ f≤H)
    (hab : a≤b) (hbc : b≤c) (hde : d≤e) (hef : e≤f)
    (hne : a≠d ∨ b≠e ∨ c≠f)
    (hcol : (N+a)^3+(N+b)^3+(N+c)^3=(N+d)^3+(N+e)^3+(N+f)^3) :
    (H^3-32*N=24*H →
      CubeRepeatedShape H a b c d e f ∨ CubeRepeatedShape H d e f a b c) ∧
    (a<b → b<c → d<e → e<f → H^3-32*N=2*H^2+11*H+8 →
      CubeDistinctShape H a b c d e f ∨ CubeDistinctShape H d e f a b c) := by
  have hHp : 0<H := by omega
  have h8 : 8*H≤H^2 := by
    have hh := mul_nonneg (show 0≤H-8 by omega) (le_of_lt hHp)
    nlinarith only [hh]
  have hcub := mul_nonneg (show 0≤H-8 by omega) (sq_nonneg H)
  have haux (hE : H^3-32*N≤2*H^2+11*H+8) :
      ((H^3-32*N=24*H → CubeRepeatedShape H a b c d e f) ∧
       (a<b → e<f → H^3-32*N=2*H^2+11*H+8 → CubeDistinctShape H a b c d e f)) ∨
      ((H^3-32*N=24*H → CubeRepeatedShape H d e f a b c) ∧
       (d<e → b<c → H^3-32*N=2*H^2+11*H+8 → CubeDistinctShape H d e f a b c)) := by
    have hwidth : H^3<64*N := by nlinarith only [hcub,h8,hE,hH]
    obtain ⟨hs,_,hcases⟩ := near_extremal_cube_structure N H a b c d e f
      hN hwidth ha hb hc hd he hf hab hbc hde hef hne hcol
    rcases hcases with ⟨hg,hL⟩ | ⟨hg,hL⟩
    · have hloss : cubeShapeLoss H a b c d e f < 6*H^2 := by
        nlinarith only [hL,hE,hH]
      exact Or.inl (cube_oriented_equality_shapes N H a b c d e f
        hH ha hb hc hd he hf hab hbc hde hef hs hg hL hloss)
    · have hg' : cubeSecondGap d e f a b c = -2 := by
        unfold cubeSecondGap at hg ⊢
        omega
      have hloss : cubeShapeLoss H d e f a b c < 6*H^2 := by
        nlinarith only [hL,hE,hH]
      exact Or.inr (cube_oriented_equality_shapes N H d e f a b c
        hH hd he hf ha hb hc hde hef hab hbc hs.symm hg' hL hloss)
  constructor
  · intro heq
    have hE : H^3-32*N≤2*H^2+11*H+8 := by nlinarith only [heq,h8,hHp]
    rcases haux hE with h | h
    · exact Or.inl (h.1 heq)
    · exact Or.inr (h.1 heq)
  · intro hab' hbc' hde' hef' heq
    have hE : H^3-32*N≤2*H^2+11*H+8 := by omega
    rcases haux hE with h | h
    · exact Or.inl (h.2 hab' hef' heq)
    · exact Or.inr (h.2 hde' hbc' heq)

/-- Strict equality requires a square width of the displayed form. -/
theorem strict_cube_equality_width (N H : ℤ)
    (hN : 1000000000000000000≤N) (h : StrictThreeCubeCollision N H)
    (heq : H^3-32*N=2*H^2+11*H+8) :
    ∃ m : ℤ, 0<m ∧ H=4*m^2+3 := by
  have hH := cube_exact_width_cutoff N H hN (strict_cube_to_three N H h)
  obtain ⟨a,b,c,d,e,f,ha,hab,hbc,hc,hd,hde,hef,hf,hne,hcol⟩ := h
  have hcollision : (N+(a-N))^3+(N+(b-N))^3+(N+(c-N))^3 =
      (N+(d-N))^3+(N+(e-N))^3+(N+(f-N))^3 := by
    convert hcol using 1 <;> ring
  have hnontriv : a-N≠d-N ∨ b-N≠e-N ∨ c-N≠f-N := by omega
  have hh := (cube_equality_shapes N H (a-N) (b-N) (c-N) (d-N) (e-N) (f-N)
    (by omega) hH (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hnontriv hcollision).2
      (by omega) (by omega) (by omega) (by omega) heq
  rcases hh with h | h
  · obtain ⟨m,hm,hh,_⟩ := h
    exact ⟨m,hm,hh⟩
  · obtain ⟨m,hm,hh,_⟩ := h
    exact ⟨m,hm,hh⟩

#print axioms cube_oriented_equality_shapes
#print axioms cube_equality_shapes
#print axioms strict_cube_equality_width

end NovelFreeVariants

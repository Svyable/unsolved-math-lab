import EccentricPolyaSeparation
noncomputable section
namespace EccentricPolya.Box
open Real Set MeasureTheory intervalIntegral Shoot
set_option maxHeartbeats 2400000

theorem shortMixed {a A B e X L : ℝ} {W : Field} (xp : 0 < X) (len : 512 ≤ L) (span : 16/3 ≤ L*X)
    (cw : ContinuousOn W.uncurry (strip a (a+L)))
    (band : ∀ y ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) 1, |A+B*y+e*t-1| ≤ 1/65536)
    (le : ∀ y ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) 1, X^2*(A+B*y+e*t) ≤ W (a+y) t) :
    ∃ N, HasSpace a (a+L) W N ∧
      (A+B*L/2+e/2)*L*X^2/π+L*X/10 ≤ 4*(N:ℝ) := by
  have lp : 0 < L := by linarith
  have mean : A+B*L/2+e/2 ≤ 1+1/65536 := by
    linarith [(abs_le.mp (band (L/2) ⟨by linarith,by linarith⟩ (1/2) (by constructor <;> norm_num))).2]
  have mem x (hx : x ∈ Icc a (a+L)) : x-a ∈ Icc 0 L :=
    ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩
  have lower x (hx : x ∈ Icc a (a+L)) t (ht : t ∈ Icc (0:ℝ) 1) :
      X^2*(A+B*(x-a)+e*t) ≤ W x t := by simpa using le _ (mem x hx) t ht
  rcases lt_or_ge X 1024 with low|high
  · let Y := (1-1/65536)*X
    have yp : 0 < Y := by unfold Y; linarith
    obtain ⟨m,eq⟩ := cosineFamily yp
    obtain ⟨N,h,k⟩ := separation a lp continuous_const m 0 0
    refine ⟨N,increase (by linarith) (by unfold Function.uncurry; fun_prop) cw ?_ h,?_⟩
    · intro x hx t ht
      refine le_trans ?_ (lower x hx t ht)
      unfold Y
      linarith only [sq_nonneg X,mul_le_mul_of_nonneg_left
        (abs_le.mp (band _ (mem x hx) t ht)).1 (sq_nonneg X)]
    apply Rectangle.shortMixed xp len span mean _ (by intro; linarith)
    intro _
    refine ⟨Y,⌈Y/π⌉₊,le_rfl,Nat.le_ceil _,?_⟩
    have e1 : (∑ i, ∫ y in (0:ℝ)..L, √(0-m.E i+0*y)) =
        L*(∑ j ∈ Finset.range ⌈Y/π⌉₊, Rectangle.height Y j) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => Rectangle.height Y j),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [eq,Rectangle.height,intervalIntegral.integral_const,smul_eq_mul]
    rw [e1] at k
    have ceil := Nat.ceil_lt_add_one (div_nonneg yp.le pi_pos.le)
    have c := (lt_div_iff₀ pi_pos).mp (show (⌈Y/π⌉₊:ℝ)-1 < Y/π by linarith)
    unfold Y at *
    linarith
  obtain ⟨q,n,m,C,D,cq,size,eq,gain⟩ := highFamily lp high band
  obtain ⟨N,h,k⟩ := separation a lp cq m C D
  refine ⟨N,increase (by linarith) (by unfold Function.uncurry; fun_prop) cw ?_ h,?_⟩
  · intro x hx t ht
    rw [eq]
    exact lower x hx t ht
  have w := mul_le_mul_of_nonneg_right pi_le_four xp.le
  have v := mul_le_mul_of_nonneg_right pi_le_four (show 0 ≤ L*X by positivity)
  rw [← le_sub_iff_add_le,div_le_iff₀ pi_pos]
  linarith only [k,gain,mul_le_mul_of_nonneg_left size pi_pos.le,w,v,
      mul_le_mul_of_nonneg_right len xp.le,xp]

theorem mixed {a A B e X L : ℝ} {W : Field} (freq : 1/32768 ≤ X) (len : 2097152 ≤ L)
    (cw : ContinuousOn W.uncurry (strip a (a+L)))
    (band : ∀ y ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) 1, |A+B*y+e*t-1| ≤ 1/65536)
    (le : ∀ y ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) 1, X^2*(A+B*y+e*t) ≤ W (a+y) t) :
    ∃ N, HasSpace a (a+L) W N ∧
      (A+B*L/2+e/2)*L*X^2/π+L*X/32 ≤ 4*(N:ℝ) := by
  have xp : 0 < X := by linarith
  have span : 16/3 ≤ L*X := by linarith [mul_le_mul_of_nonneg_right len xp.le]
  obtain ⟨n,w,k⟩ := shortMixed xp (by linarith : 512 ≤ L) span cw band le
  exact ⟨n,w,by linarith only [span,k]⟩

end EccentricPolya.Box
#print axioms EccentricPolya.Box.mixed
#print axioms EccentricPolya.Box.shortMixed

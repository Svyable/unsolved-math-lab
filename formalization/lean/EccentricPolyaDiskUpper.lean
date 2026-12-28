import EccentricPolyaDiskArc
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot
set_option maxHeartbeats 3000000
variable {m n : ℕ} {x a b : ℝ}

variable {δ : ℝ}

def charge (x a δ : ℝ) := ∑ i : Sectors x, (toll x a (a+δ) (order x i) : ℝ)

theorem chargeBound (xp : 1 ≤ x) (dp : 0 < δ) (da : δ ≤ a)
    (endp : a+δ ≤ 1) (small : δ^2*x ≤ 1) :
    charge x a δ ≤ ((a+δ)*x)^2/4-(a*x)^2/4+8*x := by
  have ap := dp.trans_le da
  have p : 0 < x := by linarith
  let b := a+δ
  have bp : 0 < b := by unfold b; positivity
  have est := (arcSum (mul_pos bp p) (mul_le_of_le_one_left p.le endp)).2
  have bound : (a*π)*charge x a δ ≤
      ∑ i : Sectors x, (δ*arc (b*x) (order x i) + a*π) := by
    unfold charge
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let v := arc (b*x) (order x i)
    have vp : 0 ≤ v := sqrt_nonneg _
    have e := Nat.ceil_lt_add_one (show 0 ≤ δ*(v/a)/π by positivity)
    unfold toll
    rw [add_sub_cancel_left]
    apply le_trans (mul_le_mul_of_nonneg_left e.le (show 0 ≤ a*π by positivity))
    exact le_of_eq (by change a*π*(δ*(v/a)/π+1) = δ*v+a*π; field_simp)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
  have low : δ*(b*x) ≤ a*π*x := by
    linarith only [mul_le_mul_of_nonneg_right da p.le,
      mul_le_mul_of_nonneg_left endp (show 0 ≤ δ*x by positivity),
      mul_le_mul_of_nonneg_left two_le_pi (show 0 ≤ a*x by positivity),show 0 ≤ a*x by positivity]
  have vol : δ*b^2/2 ≤ a*(b^2-a^2)/4+2*a*δ^2 := by
    unfold b
    linarith only [mul_le_mul_of_nonneg_right da (sq_nonneg δ),show 0 ≤ a*δ^2 by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < a*π by positivity)
  change _ ≤ a*π*((b*x)^2/4-(a*x)^2/4+8*x)
  linarith only [bound,low,mul_le_mul_of_nonneg_left est dp.le,
    mul_le_mul_of_nonneg_right (sectorCard xp) (show 0 ≤ a*π by positivity),
    mul_le_mul_of_nonneg_right vol (show 0 ≤ π*x^2 by positivity),
    mul_le_mul_of_nonneg_right small (show 0 ≤ a*π*x by positivity)]

theorem edgeStep (δ : ℝ) (j : ℕ) : leftEdge δ (j+1) = leftEdge δ j + δ := by
  unfold leftEdge; push_cast; ring

theorem edgeMono (dp : 0 < δ) : Monotone (leftEdge δ) := fun _ _ h =>
  mul_le_mul_of_nonneg_right (add_le_add_left (by exact_mod_cast h) _) dp.le

theorem chargeSum (xp : 1 ≤ x) (dp : 0 < δ) (small : δ^2*x ≤ 1)
    (k : ℕ) (endp : leftEdge δ k ≤ 1) :
    ∑ j ∈ Finset.range k, charge x (leftEdge δ j) δ ≤
      (leftEdge δ k*x)^2/4+8*k*x := by
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    have da : δ ≤ leftEdge δ k := by simpa [leftEdge] using edgeMono dp (Nat.zero_le k)
    have e := (edgeMono dp (Nat.le_succ k)).trans endp
    rw [edgeStep] at endp ⊢
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith only [ih e,chargeBound xp dp da endp small]

theorem upperGrid (xp : 1 ≤ x) {k : ℕ} (dp : 0 < δ) (small : δ^2*x ≤ 1)
    (endp : leftEdge δ k = 1) (sm : x*δ ≤ (k+1:ℝ)) :
    (count x:ℝ) ≤ x^2/4 + 13*(k+1:ℝ)*x := by
  have p : 0 < x := by linarith
  have e := chargeSum xp dp small k endp.le
  rw [endp,one_mul] at e
  have h (i : Sectors x) : (modes (order x i) x:ℝ) ≤ (k+1:ℝ) +
      ∑ j ∈ Finset.range k, (toll x (leftEdge δ j) (leftEdge δ j+δ) (order x i):ℝ) := by
    exact_mod_cast radialCap p.le dp (Nat.succ_pos k) (by push_cast; exact sm) endp (order x i)
  have w := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [← Nat.cast_sum,sumModes,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Finset.sum_comm] at w
  unfold charge at e
  linarith only [e,w,mul_le_mul_of_nonneg_right (sectorCard xp)
    (show 0 ≤ (k:ℝ)+1 by positivity),p]

theorem gridSize (xp : 1 ≤ x) :
    ∃ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ^2*x ≤ 1 ∧ leftEdge δ k = 1 ∧
      x*δ ≤ (k+1:ℝ) ∧ (k+1:ℝ) ≤ √x+1 := by
  have p : 0 < x := by linarith
  have np : 0 < ⌈√x⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero np.ne'
  have u := Nat.le_ceil (√x)
  have v := Nat.ceil_lt_add_one (sqrt_nonneg x)
  rw [e,Nat.cast_succ] at u v
  have cap := pow_le_pow_left₀ (sqrt_nonneg x) u 2
  rw [sq_sqrt p.le] at cap
  refine ⟨k,1/((k:ℝ)+1),by positivity,?_,?_,?_,v.le⟩
  · rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul]
    exact cap
  · unfold leftEdge; field_simp
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith only [cap]

theorem upperWeyl (xp : 1 ≤ x) : 4*(count x:ℝ) ≤ x^2 + 52*(√x+1)*x := by
  obtain ⟨k,δ,dp,small,endp,sm,le⟩ := gridSize xp
  linarith only [upperGrid xp dp small endp sm,
    mul_le_mul_of_nonneg_right le (show 0 ≤ x by linarith)]

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.chargeBound
#print axioms EccentricPolya.Disk.upperWeyl

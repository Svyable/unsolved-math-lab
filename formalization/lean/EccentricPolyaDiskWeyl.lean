import EccentricPolyaDiskTrial
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot
set_option maxHeartbeats 3000000
variable {m n : ℕ} {x a b : ℝ}

variable {δ : ℝ}

def credit (x a δ : ℝ) := ∑ i : Sectors x, (gain x a (a+δ) (order x i) : ℝ)

theorem creditBound (xp : 1 ≤ x) (dp : 0 < δ) (da : δ ≤ a)
    (endp : a+δ ≤ 1) (small : δ^2*x ≤ 1) :
    ((a+δ)*x)^2/4-(a*x)^2/4-7*x ≤ credit x a δ := by
  have ap := dp.trans_le da
  have p : 0 < x := by linarith
  let b := a+δ
  have bp : 0 < b := by unfold b; positivity
  have est := (arcSum (mul_pos ap p) (mul_le_of_le_one_left p.le (by linarith : a ≤ 1))).1
  have bound : (∑ i : Sectors x, (δ*arc (a*x) (order x i) - b*π)) ≤
      (b*π)*credit x a δ := by
    unfold credit
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let v := arc (a*x) (order x i)
    let r := δ*(v/b)/π
    have j : r-1 ≤ ((⌈r⌉₊-1:ℕ):ℝ) := by
      have h : (⌈r⌉₊:ℝ) ≤ ((⌈r⌉₊-1:ℕ):ℝ)+1 := by exact_mod_cast (by omega : ⌈r⌉₊ ≤ ⌈r⌉₊-1+1)
      linarith only [Nat.le_ceil r,h]
    unfold gain
    rw [add_sub_cancel_left]
    apply le_trans _ (mul_le_mul_of_nonneg_left j (show 0 ≤ b*π by positivity))
    exact le_of_eq (by change δ*v-b*π = b*π*(δ*(v/b)/π-1); field_simp)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
  have low : δ*(a*x) ≤ b*π*x := by
    have bl : a ≤ b := by unfold b; linarith
    linarith only [mul_le_mul_of_nonneg_right bl p.le,
      mul_le_mul_of_nonneg_left (show δ ≤ 1 by linarith) (show 0 ≤ a*x by positivity),
      mul_le_mul_of_nonneg_left two_le_pi (show 0 ≤ b*x by positivity),show 0 ≤ b*x by positivity]
  have vol : b*(b^2-a^2)/4 ≤ δ*a^2/2+b*δ^2 := by
    unfold b
    linarith only [show 0 ≤ a*δ^2 by positivity,show 0 ≤ δ^3 by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < b*π by positivity)
  change b*π*((b*x)^2/4-(a*x)^2/4-7*x) ≤ _
  linarith only [bound,low,mul_le_mul_of_nonneg_left est dp.le,
    mul_le_mul_of_nonneg_right (sectorCard xp) (show 0 ≤ b*π by positivity),
    mul_le_mul_of_nonneg_right vol (show 0 ≤ π*x^2 by positivity),
    mul_le_mul_of_nonneg_right small (show 0 ≤ b*π*x by positivity)]

theorem creditSum (xp : 1 ≤ x) (dp : 0 < δ) (small : δ^2*x ≤ 1)
    (k : ℕ) (endp : leftEdge δ k ≤ 1) :
    (leftEdge δ k*x)^2/4-7*(k+1:ℝ)*x ≤ ∑ j ∈ Finset.range k, credit x (leftEdge δ j) δ := by
  induction k with
  | zero =>
    simp only [Finset.sum_range_zero,leftEdge,Nat.cast_zero,zero_add,one_mul]
    linarith only [mul_le_mul_of_nonneg_right small (show 0 ≤ x by linarith),xp]
  | succ k ih =>
    have da : δ ≤ leftEdge δ k := by simpa [leftEdge] using edgeMono dp (Nat.zero_le k)
    have e := (edgeMono dp (Nat.le_succ k)).trans endp
    rw [edgeStep] at endp ⊢
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith only [ih e,creditBound xp dp da endp small]

theorem lowerWeyl (xp : 1 ≤ x) : x^2 - 28*(√x+1)*x ≤ 4*(count x:ℝ) := by
  obtain ⟨k,δ,dp,small,endp,_,le⟩ := gridSize xp
  have e := creditSum xp dp small k endp.le
  rw [endp,one_mul] at e
  have h (i : Sectors x) : (∑ j ∈ Finset.range k,
      (gain x (leftEdge δ j) (leftEdge δ j+δ) (order x i):ℝ)) ≤ (modes (order x i) x:ℝ) := by
    have w := radialFloor dp k x (order x i)
    rw [endp] at w
    exact_mod_cast w.realize
  have w := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [← Nat.cast_sum,sumModes,Finset.sum_comm] at w
  unfold credit at e
  linarith only [e,w,mul_le_mul_of_nonneg_right le (show 0 ≤ x by linarith)]

theorem globalWeyl (xp : 1 ≤ x) : |error x| ≤ 52*(√x+1)*x := by
  unfold error
  rw [abs_le]
  constructor <;> linarith only [upperWeyl xp,lowerWeyl xp,xp,
    mul_nonneg (sqrt_nonneg x) (show 0 ≤ x by linarith)]

/-- At large frequencies the relative leading-term error is small,
but this estimate by itself cannot resolve the boundary term. -/
theorem highRelative (xp : 10^24 ≤ x) :
    10^12 * |4*(count x:ℝ)-x^2| ≤ 53*x^2 := by
  have p : 1 ≤ x := by linarith
  have sp : 10^12 ≤ √x := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by linarith : 0 ≤ x)]
    linarith only [xp]
  have h : 10^12*(52*(√x+1)) ≤ 53*x := by
    linarith only [sq_sqrt (by linarith : 0 ≤ x),
      mul_le_mul_of_nonneg_right sp (sqrt_nonneg x),sp]
  have w := mul_le_mul_of_nonneg_right h (show 0 ≤ x by linarith)
  rcases le_total 0 (4*(count x:ℝ)-x^2) with h|h
  · rw [abs_of_nonneg h]; linarith only [w,upperWeyl p]
  · rw [abs_of_nonpos h]; linarith only [w,lowerWeyl p,mul_nonneg (sqrt_nonneg x)
      (show 0 ≤ x by linarith),p]

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.lowerWeyl
#print axioms EccentricPolya.Disk.globalWeyl
#print axioms EccentricPolya.Disk.highRelative

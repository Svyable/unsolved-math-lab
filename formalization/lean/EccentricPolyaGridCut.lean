import EccentricPolyaDiskSamples
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory Disk
set_option maxHeartbeats 3200000
variable {d r t C : ℝ} {k : ℕ}

variable {y : ℝ}

/-- At the barrier use the previous integer squared frequency, even
when the barrier square is itself integral. Only one restriction is used. -/
theorem gridScale (hr : 0 < r) (inside : |d| < 1-r) (c : Coordinates d r)
    (sample : ∀ n : ℕ, (n:ℝ)-1 ≤ (y^11)^2 → |Disk.error (√(n:ℝ))|+3 ≤ C*y^7) (big : 10^7 ≤ y)
    (bad : 4*k ≤ (1-r^2)*c.mu k) (bar : (1-r^2)*(y^11)^2 = 4*k)
    (split : Restricts c (√((⌈(y^11)^2⌉₊ - 1 : ℕ):ℝ))) :
    (1-r)*y^4 ≤ C := by
  have hp := (abs_nonneg d).trans_lt inside
  have ap : 0 < 1-r^2 := by nlinarith
  have yp : 0 < y := by linarith
  let x := y^11
  have xp : 0 < x := by unfold x; positivity
  have x1 : 2 ≤ x := by
    unfold x
    linarith only [pow_le_pow_left₀ (by norm_num) big 11]
  let n := ⌈x^2⌉₊-1
  let m := ⌈(r*x)^2⌉₊
  have np : 0 < ⌈x^2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have na : x^2 ≤ (n:ℝ)+1 := by
    have e : n+1 = ⌈x^2⌉₊ := by unfold n; omega
    rw [← Nat.cast_add_one,e]; exact Nat.le_ceil _
  have nb : (n:ℝ) < x^2 := Nat.lt_ceil.mp (by unfold n; omega)
  have pos : 0 < (n:ℝ) := by nlinarith
  have ma : (r*x)^2 ≤ (m:ℝ) := Nat.le_ceil _
  have mb : (m:ℝ) < (r*x)^2+1 := Nat.ceil_lt_add_one (by positivity)
  have na' : x ≤ √(n:ℝ)+1 := by
    apply le_of_sq_le_sq _ (by positivity : 0 ≤ √(n:ℝ)+1)
    nlinarith [sq_sqrt pos.le,sqrt_nonneg (n:ℝ)]
  have mb' : √(m:ℝ) ≤ r*x+1 := by
    apply le_of_sq_le_sq _ (by positivity : 0 ≤ r*x+1)
    rw [sq_sqrt (by positivity)]
    linarith only [mb,mul_pos hr xp]
  have cap : c.neumannIndex (√(n:ℝ)) ≤ (k:ℕ∞) := by
    by_contra! h
    have u : c.mu k ≤ (√(n:ℝ))^2 := csInf_le (c.boundedLevels _)
      ⟨_,sqrt_pos.mpr pos,rfl,h⟩
    rw [sq_sqrt pos.le] at u
    exact (bad.trans_lt (mul_lt_mul_of_pos_left (u.trans_lt nb) ap)).ne bar.symm
  have gap : Disk.count (√(n:ℝ)) ≤ k + Disk.count (√(m:ℝ)) := by
    have h : r*√(n:ℝ) ≤ √(m:ℝ) := by
      have e := sqrt_le_sqrt ma
      rw [sqrt_sq (mul_pos hr xp).le] at e
      have a := sqrt_le_sqrt nb.le
      rw [sqrt_sq xp.le] at a
      exact (mul_le_mul_of_nonneg_left a hr.le).trans e
    apply ENat.natCast_le_natCast.mp
    rw [Nat.cast_add]
    exact (restrictionRank c split).trans (add_le_add cap (ENat.natCast_le_natCast.mpr
      (Disk.monotone (mul_nonneg hr.le (sqrt_nonneg _)) h)))
  have e : (Disk.count (√(n:ℝ)):ℝ) ≤ k + (Disk.count (√(m:ℝ)):ℝ) := by exact_mod_cast gap
  have l := sample n (by change (n:ℝ)-1 ≤ x^2; linarith)
  have h := sample m (by
    change (m:ℝ)-1 ≤ x^2
    linarith only [mb,pow_le_pow_left₀ (mul_pos hr xp).le
      (mul_le_of_le_one_left xp.le (show r ≤ 1 by linarith)) 2])
  have left := neg_le_abs (Disk.error (√(n:ℝ)))
  have right := le_abs_self (Disk.error (√(m:ℝ)))
  have cost : (1-r^2)*x^2 + 2*(1-r)*x ≤ 4*k + 2*C*y^7 := by
    unfold Disk.error at left right l h
    linarith only [e,l,h,left,right,na,mb,na',mb',sq_sqrt pos.le,
      sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)]
  apply le_of_mul_le_mul_right _ (show 0 < y^7 by positivity)
  unfold x at cost
  linarith only [cost,bar]

theorem sampledScale (hr : 0 < r) (inside : |d| < 1-r) (c : Coordinates d r)
    (large : 1 ≤ C) (sample : SampleTail C) (big : 10^7 ≤ y)
    (bad : 4*k ≤ (1-r^2)*c.mu k) (bar : (1-r^2)*(y^11)^2 = 4*k)
    (split : Restricts c (√((⌈(y^11)^2⌉₊ - 1 : ℕ):ℝ))) :
    (1-r)*y^4 ≤ C := by
  exact gridScale hr inside c (sampleScale large sample big) big bad bar split

theorem gridRegime (hr : 0 < r) (inside : |d| < 1-r) (kp : 1 ≤ k)
    (c : Coordinates d r) (large : 1 ≤ C)
    (sample : ∀ {y : ℝ}, 10^7 ≤ y → ∀ n : ℕ, (n:ℝ)-1 ≤ (y^11)^2 → |Disk.error (√(n:ℝ))|+3 ≤ C*y^7)
    (region : indexCap C ≤ k)
    (split : Restricts c (√((⌈4*(k:ℝ)/(1-r^2)⌉₊-1:ℕ):ℝ))) :
    (1-r^2)*c.mu k < 4*k := by
  by_contra! bad
  obtain ⟨y,one,bar⟩ := barrierRoot hr inside kp
  have huge : 10^7 ≤ y := by
    by_contra! lt
    have a := Nat.ceil_le.mp region
    have b : (380000000:ℝ) ≤ 380000000*C^3 := by
      linarith only [show 1 ≤ C^3 from one_le_pow₀ large]
    have v := pow_le_pow_left₀ (by positivity) b 18
    have z := le_mul_of_one_le_left (show 0 ≤ (380000000*C^3)^18 by positivity) large
    linarith only [a,bar,v,z,sq_nonneg (r*y^11),pow_le_pow_left₀ (by positivity) lt.le 22]
  have hp := (abs_nonneg d).trans_lt inside
  have ap : 0 < 1-r^2 := by nlinarith
  rw [← bar,mul_div_cancel_left₀ _ ap.ne'] at split
  have scale := gridScale hr inside c (sample huge) huge bad bar split
  have lt := (sharpFailure hr inside kp c bad one bar large scale).2
  linarith only [Nat.ceil_le.mp region,lt]

theorem sampledRegime (hr : 0 < r) (inside : |d| < 1-r) (kp : 1 ≤ k)
    (c : Coordinates d r) (large : 1 ≤ C) (sample : SampleTail C)
    (region : indexCap C ≤ k)
    (split : Restricts c (√((⌈4*(k:ℝ)/(1-r^2)⌉₊-1:ℕ):ℝ))) :
    (1-r^2)*c.mu k < 4*k := by
  exact gridRegime hr inside kp c large (fun big => sampleScale large sample big) region split

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.sampledScale
#print axioms EccentricPolya.Ring.sampledRegime

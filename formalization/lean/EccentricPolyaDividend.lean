import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! THIN-RINGS §2b. For a decreasing concave phase, the entire cost of
averaging the ceiling is at most half the initial reciprocal speed. -/
namespace EccentricPolya.Dividend
open MeasureTheory Set intervalIntegral
noncomputable section
set_option maxHeartbeats 1000000

private theorem cell {a b R y : ℝ} {f : ℝ → ℝ} (ab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (minor : ∀ x ∈ Ioo a b, R*y + (x-a) ≤ R*f x) :
    2*R*y*(b-a)+(b-a)^2 ≤ 2*R*(∫ x in a..b, f x) := by
  have hi : IntervalIntegrable (fun x => R*y+(x-a)) volume a b :=
    (by fun_prop : Continuous (fun x : ℝ => R*y+(x-a))).intervalIntegrable _ _
  have he := integral_mono_on_of_le_Ioo ab hi (hf.const_mul R) minor
  rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt
    (f := fun x => R*y*x+(x-a)^2/2) (fun x _ => by
      convert ((hasDerivAt_id' x).const_mul (R*y)).add
        ((((hasDerivAt_id' x).sub_const a).pow 2).div_const 2) using 1
      all_goals first | rfl | ring) hi] at he
  linarith

/-- R bounds inverse speed by secants. The integrand can exceed the sawtooth. -/
theorem average {P R f : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (cont : ContinuousOn P (Icc a b))
    (pos : ∀ x ∈ Icc a b, 0 < R x)
    (speed : ∀ x ∈ Icc a b, ∀ z ∈ Icc a b, x ≤ z →
      z-x ≤ R x*(P x-P z) ∧ R z*(P x-P z) ≤ z-x)
    (hf : IntervalIntegrable f volume a b)
    (low : ∀ x ∈ Icc a b, (⌈P x⌉ : ℝ) - P x ≤ f x) :
    b-a-R a ≤ 2*(∫ x in a..b, f x) := by
  suffices ∀ n : ℕ, ∀ t ∈ Icc a b, ⌈P t⌉ ≤ ⌈P b⌉ + (n:ℤ) →
      b-t-R t ≤ 2*(∫ x in t..b, f x) by
    exact this (⌈P a⌉ - ⌈P b⌉).toNat a (left_mem_Icc.mpr ab) (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht bound
    have rt := pos t ht
    have sub : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1 le_rfl
    have it : IntervalIntegrable f volume t b := hf.mono_set (by
      rw [uIcc_of_le ht.2, uIcc_of_le ab]; exact sub)
    let j := ⌈P t⌉ - 1
    have jt : (j:ℝ) < P t := by
      simp only [j, Int.cast_sub, Int.cast_one]
      linarith [Int.ceil_lt_add_one (P t)]
    by_cases last : (j:ℝ) < P b
    · have le := (speed t ht b (right_mem_Icc.mpr ab) ht.2).1
      have wh : b-t ≤ R t := by
        have h : P t - P b ≤ 1 := by
          simp only [j, Int.cast_sub, Int.cast_one] at last
          linarith [Int.le_ceil (P t)]
        exact le.trans ((mul_le_mul_of_nonneg_left h rt.le).trans (by simp))
      have nonneg := integral_nonneg ht.2 (f := f) (μ := volume)
        (fun x hx => le_trans (sub_nonneg.mpr (Int.le_ceil _)) (low x (sub hx)))
      linarith
    obtain ⟨z,hz,ez⟩ := intermediate_value_Icc' ht.2 (cont.mono sub)
      (show (j:ℝ) ∈ Icc (P b) (P t) from ⟨le_of_not_gt last,jt.le⟩)
    have hz' := sub hz
    have js : ⌈P z⌉ = j := by rw [ez, Int.ceil_intCast]
    have jb : ⌈P b⌉ ≤ j := Int.ceil_le.mpr (le_of_not_gt last)
    have tail := ih (n-1) (by unfold j at jb; omega) z hz' (by unfold j at js; omega)
    have iz : IntervalIntegrable f volume t z := it.mono_set (by
      rw [uIcc_of_le hz.1, uIcc_of_le ht.2]; exact Icc_subset_Icc le_rfl hz.2)
    have zb : IntervalIntegrable f volume z b := it.mono_set (by
      rw [uIcc_of_le hz.2, uIcc_of_le ht.2]; exact Icc_subset_Icc hz.1 le_rfl)
    let y := (⌈P t⌉:ℝ) - P t
    have hy : 0 ≤ y := sub_nonneg.mpr (Int.le_ceil _)
    have ey : P t - P z = 1-y := by
      rw [ez]; simp only [j, y, Int.cast_sub, Int.cast_one]; ring
    have hy' : 0 < 1-y := by rw [← ey, ez]; linarith
    have h := speed t ht z hz' hz.1
    rw [ey] at h
    have Rle : R z ≤ R t := le_of_mul_le_mul_right (h.2.trans h.1) hy'
    have budget : R z ≤ z-t+R t*y := by
      linarith [mul_le_mul_of_nonneg_right Rle hy]
    have area := cell (R := R t) (y := y) hz.1 iz (by
      intro x hx
      have hx' : x ∈ Icc a b := sub ⟨hx.1.le,hx.2.le.trans hz.2⟩
      have l := (speed x hx' z hz' hx.2.le).1
      have px : P z < P x := sub_pos.mp (pos_of_mul_pos_right
        (lt_of_lt_of_le (sub_pos.mpr hx.2) l) (pos x hx').le)
      rw [ez] at px
      have cx : ⌈P t⌉ ≤ ⌈P x⌉ := by
        have c : j < ⌈P x⌉ := Int.lt_ceil.mpr px
        unfold j at c; omega
      have c : (⌈P t⌉:ℝ) - P x ≤ f x :=
        le_trans (sub_le_sub (by exact_mod_cast cx) le_rfl) (low x hx')
      unfold y
      linarith only [(speed t ht x hx' hx.1.le).1, mul_le_mul_of_nonneg_left c rt.le])
    rw [← integral_add_adjacent_intervals iz zb]
    apply le_of_mul_le_mul_left _ rt
    linarith only [area, mul_le_mul_of_nonneg_left tail rt.le,
      mul_le_mul_of_nonneg_left budget rt.le, sq_nonneg (z-t-R t*(1-y)),
      mul_nonneg (sq_nonneg (R t)) (mul_nonneg hy hy'.le)]

/-- Apply with P equal to the action minus ε and F the strict count.
The outer region costs at most C times its length. -/
theorem surplus {P R F : ℝ → ℝ} {η ε X δ C outside : ℝ}
    (cut : η ≤ 1-η) (cont : ContinuousOn P (Icc η (1-η)))
    (pos : ∀ x ∈ Icc η (1-η), 0 < R x)
    (speed : ∀ x ∈ Icc η (1-η), ∀ z ∈ Icc η (1-η), x ≤ z →
      z-x ≤ R x*(P x-P z) ∧ R z*(P x-P z) ≤ z-x)
    (hf : IntervalIntegrable (fun x => F x - P x) volume η (1-η))
    (low : ∀ x ∈ Icc η (1-η), (⌈P x⌉ : ℝ) ≤ F x)
    (start : R η ≤ 4/(X*η)) (edge : -C*(2*η+δ) ≤ outside) :
    (1-2*η)*(1/2-ε) - 2/(X*η) - C*(2*η+δ) ≤
      (∫ x in η..1-η, (F x - P x) - ε) + outside := by
  have h := average cut cont pos speed hf (fun x hx => sub_le_sub (low x hx) le_rfl)
  rw [intervalIntegral.integral_sub hf intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  linarith [show 4/(X*η) = 2*(2/(X*η)) by ring]

open Real

/-- Normalized transverse interval [0,1], with the shift absorbed in A.
No bound on the second derivative is required. -/
def action (A : ℝ → ℝ) (X v : ℝ) :=
  ∫ t in (0:ℝ)..1, X / π * √(A t - v^2)

def rate (A : ℝ → ℝ) (X v : ℝ) :=
  ∫ t in (0:ℝ)..1, X / π * (v / √(A t - v^2))

theorem actionSpeed {A : ℝ → ℝ} {X η : ℝ} (hc : Continuous A) (hX : 0 < X)
    (he : 0 < η) (cut : η ≤ 1-η)
    (band : ∀ t ∈ Icc (0:ℝ) 1, 1-η^2 ≤ A t ∧ A t ≤ 1+η^2) :
    (∀ v ∈ Icc η (1-η), X*η/4 ≤ rate A X v) ∧
    ∀ v ∈ Icc η (1-η), ∀ w ∈ Icc η (1-η),
      rate A X v * (w-v) ≤ action A X v - action A X w := by
  have q v (hv : v ∈ Icc η (1-η)) t (ht : t ∈ Icc (0:ℝ) 1) :
      0 < A t - v^2 ∧ A t - v^2 ≤ 1 := by
    obtain ⟨l,u⟩ := band t ht
    obtain ⟨lo,hi⟩ := hv
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1-η+v by linarith)]
    · nlinarith
  have ri v (hv : v ∈ Icc η (1-η)) :
      IntervalIntegrable (fun t => X / π * (v / √(A t - v^2))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (continuousOn_const.div
      (hc.continuousOn.sub continuousOn_const).sqrt
      (fun t ht => (sqrt_pos.2 (q v hv t ht).1).ne'))
  have ai (v : ℝ) : IntervalIntegrable (fun t => X / π * √(A t - v^2)) volume 0 1 :=
    (by fun_prop : Continuous fun t => X / π * √(A t - v^2)).intervalIntegrable _ _
  constructor
  · intro v hv
    have h := integral_mono_on zero_le_one
      (intervalIntegrable_const (c := X*η/4)) (ri v hv) (by
        intro t ht
        have lt := sqrt_pos.2 (q v hv t ht).1
        have le := sqrt_le_one.2 (q v hv t ht).2
        rw [show X*η/4 = X/4*η by ring]
        exact mul_le_mul (div_le_div_of_nonneg_left hX.le pi_pos pi_le_four)
          ((le_div_iff₀ lt).2 ((mul_le_of_le_one_right he.le le).trans hv.1))
          he.le (div_nonneg hX.le pi_pos.le))
    simpa [rate,intervalIntegral.integral_const] using h
  intro v hv w hw
  unfold rate action
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub (ai v) (ai w)]
  apply integral_mono_on zero_le_one ((ri v hv).mul_const _) ((ai v).sub (ai w))
  intro t ht
  rw [mul_assoc, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hX.le pi_pos.le)
  rw [div_mul_eq_mul_div, div_le_iff₀ (sqrt_pos.2 (q v hv t ht).1)]
  linarith only [sq_sqrt (q v hv t ht).1.le,sq_sqrt (q w hw t ht).1.le,
    sq_nonneg (v-w),sq_nonneg (√(A t-v^2)-√(A t-w^2))]

theorem affineSurplus {A F : ℝ → ℝ} {X η ε : ℝ} (hc : Continuous A)
    (hX : 0 < X) (he : 0 < η) (cut : η ≤ 1-η)
    (band : ∀ t ∈ Icc (0:ℝ) 1, 1-η^2 ≤ A t ∧ A t ≤ 1+η^2)
    (hf : IntervalIntegrable F volume η (1-η))
    (low : ∀ x ∈ Icc η (1-η), (⌈action A X x - ε⌉ : ℝ) ≤ F x) :
    (1-2*η)*(1/2-ε) - 2/(X*η) ≤
      ∫ x in η..1-η, F x - action A X x := by
  have ac : Continuous (action A X) := by
    unfold action
    exact continuous_parametric_intervalIntegral_of_continuous'
      (f := fun v t => X / π * √(A t - v^2)) (by unfold Function.uncurry; fun_prop) 0 1
  obtain ⟨lower,tan⟩ := actionSpeed hc hX he cut band
  have rp v hv : 0 < rate A X v := lt_of_lt_of_le (by positivity) (lower v hv)
  have h := surplus (P := fun x => action A X x - ε)
    (R := fun x => (rate A X x)⁻¹) (C := 0) (δ := 0) (outside := 0) (ε := ε)
    cut (ac.sub continuous_const).continuousOn (fun v hv => inv_pos.mpr (rp v hv))
    (by
      intro v hv w hw _
      simp only [sub_sub_sub_cancel_right]
      exact ⟨(le_inv_mul_iff₀ (rp v hv)).mpr (tan v hv w hw),
        (inv_mul_le_iff₀ (rp w hw)).mpr (by linarith only [tan w hw v hv])⟩)
    (hf.sub ((ac.sub continuous_const).intervalIntegrable _ _)) low
    (X := X) (by
      rw [inv_le_iff_one_le_mul₀ (rp η (left_mem_Icc.mpr cut)), div_mul_eq_mul_div,
        le_div_iff₀ (by positivity)]
      linarith [lower η (left_mem_Icc.mpr cut)]) (by simp)
  simpa only [zero_mul, sub_zero, add_zero,
    show ∀ a b : ℝ, a - (b - ε) - ε = a - b by intros; ring] using h

/-- At η = 1/64 the two edges may lose 3/2 per unit length over
a combined 3/64. There is still a quarter mode in reserve. -/
theorem quarter {A F : ℝ → ℝ} {X outside : ℝ} (hc : Continuous A)
    (hX : 1024 ≤ X)
    (band : ∀ t ∈ Icc (0:ℝ) 1, 1-1/4096 ≤ A t ∧ A t ≤ 1+1/4096)
    (hf : IntervalIntegrable F volume (1/64) (1-1/64))
    (low : ∀ x ∈ Icc (1/64:ℝ) (1-1/64), (⌈action A X x - 1/64⌉ : ℝ) ≤ F x)
    (edge : -(3/2)*(3/64) ≤ outside) :
    1/4 ≤ (∫ x in (1/64:ℝ)..1-1/64, F x - action A X x) + outside := by
  have h := affineSurplus hc (by linarith : 0 < X) (by norm_num : (0:ℝ) < 1/64)
    (by norm_num) (by norm_num at band ⊢; exact band) hf low
  have e : 2/(X*(1/64)) ≤ 1/8 := (div_le_iff₀ (by linarith)).2 (by linarith)
  linarith

/-- Positive Neumann phase in turns of π, on the normalized interval.
A constant lower bound on the radicand controls the affine slope term. -/
theorem ceiling {A φ : ℝ → ℝ} {v X e m ε : ℝ} (hc : Continuous A)
    (hm : 0 < m) (he : 0 ≤ ε) (small : |e| ≤ 4*π*m*ε)
    (band : ∀ t ∈ Icc (0:ℝ) 1, m ≤ A t-v^2)
    (ode : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt φ
      (X/π*√(A t-v^2) + e*sin (2*π*φ t)/(4*π*(A t-v^2))) t) :
    ⌈action A X v - ε⌉ ≤ ⌈φ 1 - φ 0⌉ := by
  let g t := X/π*√(A t-v^2)
  let d t := g t + e*sin (2*π*φ t)/(4*π*(A t-v^2))
  have pc : ContinuousOn φ (Icc 0 1) := fun t ht => (ode t ht).continuousAt.continuousWithinAt
  have gc : Continuous g := by unfold g; fun_prop
  have dc : ContinuousOn d (Icc 0 1) := by
    apply gc.continuousOn.add
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have p := hm.trans_le (band t ht)
      exact (mul_pos (mul_pos (by norm_num) pi_pos) p).ne'
  have di : IntervalIntegrable d volume 0 1 :=
    dc.intervalIntegrable_of_Icc zero_le_one
  have gi := gc.intervalIntegrable (0:ℝ) 1 (μ := volume)
  have comp := integral_mono_on zero_le_one (gi.sub (intervalIntegrable_const (c := ε))) di (by
    intro t ht
    have b := band t ht
    have p := hm.trans_le b
    have l : -ε ≤ e*sin (2*π*φ t)/(4*π*(A t-v^2)) := by
      rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) pi_pos) p)]
      have u : |e*sin (2*π*φ t)| ≤ |e| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
      linarith only [(abs_le.mp u).1,small,mul_le_mul_of_nonneg_left b
        (show 0 ≤ 4*π*ε by positivity)]
    unfold d
    linarith)
  rw [intervalIntegral.integral_sub gi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul,
    integral_eq_sub_of_hasDerivAt_of_le zero_le_one pc
      (fun t ht => ode t (Ioo_subset_Icc_self ht)) di] at comp
  exact Int.ceil_mono (by simpa [action,g] using comp : action A X v - ε ≤ φ 1 - φ 0)

/-- Numerical version of §2b. The spectral input is an endpoint phase
count, without an assumed error estimate or an averaged surplus. -/
theorem neumannQuarter {A F : ℝ → ℝ} {X e outside : ℝ} (hc : Continuous A)
    (hX : 1024 ≤ X) (slope : |e| ≤ 1/2048)
    (band : ∀ t ∈ Icc (0:ℝ) 1, 1-1/4096 ≤ A t ∧ A t ≤ 1+1/4096)
    (hf : IntervalIntegrable F volume (1/64) (1-1/64))
    (phase : ∀ v ∈ Icc (1/64:ℝ) (1-1/64), ∃ φ : ℝ → ℝ,
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt φ
        (X/π*√(A t-v^2) + e*sin (2*π*φ t)/(4*π*(A t-v^2))) t) ∧
      (⌈φ 1 - φ 0⌉ : ℝ) ≤ F v)
    (edge : -(3/2)*(3/64) ≤ outside) :
    1/4 ≤ (∫ x in (1/64:ℝ)..1-1/64, F x - action A X x) + outside := by
  refine quarter hc hX band hf ?_ edge
  intro v hv
  obtain ⟨φ,ode,count⟩ := phase v hv
  have b : ∀ t ∈ Icc (0:ℝ) 1, 1/64 ≤ A t-v^2 := by
    intro t ht
    nlinarith [(band t ht).1,hv.1,hv.2,
      mul_nonneg (sub_nonneg.mpr hv.2) (show 0 ≤ 1-1/64+v by linarith [hv.1])]
  have est := ceiling hc (by norm_num) (by norm_num : (0:ℝ) ≤ 1/64)
    (by linarith [two_le_pi] : |e| ≤ 4*π*(1/64)*(1/64)) b ode
  exact le_trans (by exact_mod_cast est) count

end
end EccentricPolya.Dividend
#print axioms EccentricPolya.Dividend.average
#print axioms EccentricPolya.Dividend.surplus
#print axioms EccentricPolya.Dividend.affineSurplus
#print axioms EccentricPolya.Dividend.quarter
#print axioms EccentricPolya.Dividend.ceiling
#print axioms EccentricPolya.Dividend.neumannQuarter

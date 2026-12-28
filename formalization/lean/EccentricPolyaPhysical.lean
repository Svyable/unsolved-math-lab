import EccentricPolyaFree
import EccentricPolyaDividend

/-! The integrated Neumann dividend for the physical transverse form.
There are no spectral hypotheses in physicalQuarter. -/
noncomputable section
namespace EccentricPolya.Shoot
open Real Set MeasureTheory intervalIntegral Dividend
set_option maxHeartbeats 2000000

def potential (A : ℝ → ℝ) (X v t : ℝ) := X^2*(A t-v^2)
def count (A : ℝ → ℝ) (X v : ℝ) : ℝ :=
  ((index false (potential A X v) 0 1).toNat : ℝ)

variable {A : ℝ → ℝ} {X v e : ℝ}

theorem normalized (ca : Continuous A) (da : ∀ t, HasDerivAt A e t) (hx : 0 < X)
    (pos : ∀ t ∈ Icc (0:ℝ) 1, v^2 < A t) :
    ∃ φ : ℝ → ℝ,
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt φ
        (X/π*√(A t-v^2) + e*sin (2*π*φ t)/(4*π*(A t-v^2))) t) ∧
      (⌈φ 1 - φ 0⌉ : ℝ) ≤ count A X v := by
  let q := potential A X v
  have cq : Continuous q := by unfold q potential; fun_prop
  have dq t (_ : t ∈ Icc (0:ℝ) 1) : HasDerivAt q (X^2*e) t :=
    ((da t).sub_const (v^2)).const_mul (X^2)
  obtain ⟨fin,θ,start,ode,law⟩ := neumannLaw zero_lt_one cq dq (by
    intro t ht
    exact mul_pos (sq_pos_of_pos hx) (sub_pos.mpr (pos t ht)))
  refine ⟨fun t => θ t/π,?_,?_⟩
  · intro t ht
    have r := sub_pos.mpr (pos t ht)
    convert (ode t ht).div_const π using 1
    all_goals try rfl
    unfold q potential
    rw [sqrt_mul (sq_nonneg X),sqrt_sq hx.le,show 2*π*(θ t/π) = 2*θ t by field_simp]
    field_simp
  · have le := spectralTrials zero_lt_one cq fin
    rw [law] at le
    change (⌈θ 1 / π - θ 0 / π⌉ : ℝ) ≤ count A X v
    rw [start,← sub_div]
    apply le_trans (b := (↑(⌈(θ 1-π/2)/π⌉₊) : ℝ))
    · have h : ⌈(θ 1-π/2)/π⌉ ≤ (⌈(θ 1-π/2)/π⌉₊ : ℤ) := by
        rw [← Int.ceil_toNat]; exact Int.self_le_toNat _
      exact_mod_cast h
    · unfold count
      exact_mod_cast le

theorem countIntegrable (ca : Continuous A) {l r : ℝ} (hl : 0 ≤ l) (lr : l ≤ r) :
    IntervalIntegrable (count A X) volume l r := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le lr]
  intro x hx y _ le
  unfold count
  apply Nat.cast_le.mpr
  apply indexMono zero_lt_one (by unfold potential; fun_prop) (by unfold potential; fun_prop)
  intro t _
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (pow_le_pow_left₀ (hl.trans hx.1) le 2)) (sq_nonneg X)

theorem edge (a e : ℝ) (hx : 0 < X) (v : ℝ) :
    -1 ≤ count (fun t => a+e*t) X v - action (fun t => a+e*t) X v := by
  have h := physicalC₀ (X^2*(a-v^2)) (X^2*e) zero_lt_one false
  rw [show (fun t => X^2*(a-v^2)+X^2*e*t) = potential (fun t => a+e*t) X v by
    funext; unfold potential; ring] at h
  have k : (∫ t in (0:ℝ)..1, √(X^2*(a-v^2)+X^2*e*t))/π =
      action (fun t => a+e*t) X v := by
    unfold action
    rw [show (fun t => √(X^2*(a-v^2)+X^2*e*t)) =
      (fun t => X*√(a+e*t-v^2)) by
        funext t
        rw [show X^2*(a-v^2)+X^2*e*t = X^2*(a+e*t-v^2) by ring,
          sqrt_mul (sq_nonneg X),sqrt_sq hx.le],
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    ring
  unfold count
  linarith only [h,k]

/-- A quarter mode per unit longitudinal length after integration.
The physical Neumann count is the strict H¹ negative index. -/
theorem physicalQuarter (a e X : ℝ) (hX : 1024 ≤ X)
    (band : ∀ t ∈ Icc (0:ℝ) 1, 1-1/4096 ≤ a+e*t ∧ a+e*t ≤ 1+1/4096) :
    1/4 ≤ ∫ v in (0:ℝ)..(65/64),
      count (fun t => a+e*t) X v - action (fun t => a+e*t) X v := by
  let A t := a+e*t
  let F v := count A X v - action A X v
  have ca : Continuous A := by unfold A; fun_prop
  have ac : Continuous (action A X) := by
    unfold action
    exact continuous_parametric_intervalIntegral_of_continuous'
      (f := fun v t => X / π * √(A t-v^2)) (by unfold Function.uncurry; fun_prop) 0 1
  have fi {l r : ℝ} (hl : 0 ≤ l) (lr : l ≤ r) : IntervalIntegrable F volume l r :=
    (countIntegrable ca hl lr).sub (ac.intervalIntegrable _ _)
  have xp : 0 < X := by linarith
  have outer {l r : ℝ} (hl : 0 ≤ l) (lr : l ≤ r) : l-r ≤ ∫ v in l..r, F v := by
    have h := integral_mono_on lr (intervalIntegrable_const (c := (-1:ℝ))) (fi hl lr)
      (fun v _ => edge a e xp v)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    linarith
  have slope : |e| ≤ 1/2048 := by
    obtain ⟨l,u⟩ := band 0 (left_mem_Icc.mpr zero_le_one)
    obtain ⟨l',u'⟩ := band 1 (right_mem_Icc.mpr zero_le_one)
    rw [abs_le]; constructor <;> linarith
  have mid := neumannQuarter (A:=A) (F:=count A X)
    (outside := (∫ v in (0:ℝ)..1/64, F v)+(∫ v in (1-1/64:ℝ)..65/64, F v))
    ca hX slope band (countIntegrable ca (by norm_num) (by norm_num)) (by
      intro v hv
      apply normalized ca (fun t => by simpa [A] using (((hasDerivAt_id' t).const_mul e).const_add a)) xp
      intro t ht
      have lo : 1-1/4096 ≤ A t := (band t ht).1
      nlinarith [pow_le_pow_left₀ (by linarith [hv.1] : 0 ≤ v) hv.2 2])
    (by linarith only [outer (l:=0) (r:=1/64) le_rfl (by norm_num),
      outer (l:=1-1/64) (r:=65/64) (by norm_num) (by norm_num)])
  change 1/4 ≤ ∫ v in (0:ℝ)..65/64, F v
  change 1/4 ≤ (∫ v in (1/64:ℝ)..1-1/64, F v) + _ at mid
  rw [← integral_add_adjacent_intervals (fi (l:=0) (r:=1/64) le_rfl (by norm_num))
    (fi (by norm_num) (by norm_num)),← integral_add_adjacent_intervals
    (fi (l:=1/64) (r:=1-1/64) (by norm_num) (by norm_num)) (fi (by norm_num) (by norm_num))]
  linarith only [mid]

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.normalized
#print axioms EccentricPolya.Shoot.physicalQuarter

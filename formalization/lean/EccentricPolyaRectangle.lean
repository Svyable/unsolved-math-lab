import EccentricPolyaCutoff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace EccentricPolya.Rectangle
open Real MeasureTheory intervalIntegral
noncomputable section
set_option maxHeartbeats 1500000

def height (X x : ℝ) := √(X^2 - π^2*x^2)

private theorem drop {X j t : ℝ} (hj : 0 ≤ j) (ht : 0 ≤ t) (hu : t ≤ 1) :
    height X (j+t) ≤ height X j - (height X j-height X (j+1))*t^2/2 := by
  have h x : 0 ≤ height X x := sqrt_nonneg _
  have e x : height X x ^ 2 = max (X^2-π^2*x^2) 0 := sq_sqrt'
  have lo : height X (j+t) ≤ height X j := by
    apply sqrt_le_sqrt
    linarith only [mul_le_mul_of_nonneg_left (show j^2 ≤ (j+t)^2 by nlinarith) (sq_nonneg π)]
  rcases (h j).eq_or_lt with z|p
  · linarith [mul_nonneg (h (j+1)) (sq_nonneg t),
      show height X j*t^2 = 0 by rw [← z,zero_mul]]
  have ej : height X j ^ 2 = X^2-π^2*j^2 := sq_sqrt (sqrt_pos.mp p).le
  have deficit : t^2*(height X j ^ 2 - height X (j+1)^2) ≤
      height X j^2 - height X (j+t)^2 := by
    rw [e (j+t)]
    rcases le_total 0 (X^2-π^2*(j+t)^2) with pos|neg
    · rw [max_eq_left pos]
      have last : X^2-π^2*(j+1)^2 ≤ height X (j+1)^2 := by rw [e]; exact le_max_left _ _
      rw [ej]
      linarith only [mul_le_mul_of_nonneg_left last (sq_nonneg t),
        show 0 ≤ π^2*j*t*(1-t) by have := sub_nonneg.mpr hu; positivity]
    · rw [max_eq_right neg]
      linarith only [mul_nonneg (sq_nonneg t) (sq_nonneg (height X (j+1))),
        mul_nonneg (show 0 ≤ 1-t^2 by nlinarith) (sq_nonneg (height X j))]
  have last : height X (j+1) ≤ height X j := by
    apply sqrt_le_sqrt
    linarith only [mul_le_mul_of_nonneg_left (show j^2 ≤ (j+1)^2 by linarith) (sq_nonneg π)]
  apply le_of_mul_le_mul_left _ p
  linarith only [deficit,sq_nonneg (height X j-height X (j+t)),
    mul_nonneg (sq_nonneg t) (mul_nonneg (h (j+1)) (sub_nonneg.mpr last))]

theorem rectangles (X : ℝ) (N : ℕ) :
    (∫ x in (0:ℝ)..N, height X x) + (height X 0-height X N)/6 ≤
      ∑ j ∈ Finset.range N, height X j := by
  have hc : Continuous (height X) := by unfold height; fun_prop
  induction N with
  | zero => simp
  | succ n ih =>
    let j := (n:ℝ)
    let d := height X j - height X (j+1)
    have c : Continuous (fun t : ℝ => height X j - d*t^2/2) := by fun_prop
    have hi := c.intervalIntegrable 0 1 (μ := volume)
    have m := integral_mono_on zero_le_one
      ((show Continuous (fun t => height X (j+t)) by fun_prop).intervalIntegrable _ _) hi
      (fun t ht => drop (show 0 ≤ j by unfold j; positivity) ht.1 ht.2)
    rw [integral_comp_add_left,add_zero,integral_eq_sub_of_hasDerivAt
      (f := fun t => height X j*t - d*t^3/6) (fun t _ => by
        convert ((hasDerivAt_id' t).const_mul (height X j)).sub
          ((((hasDerivAt_id' t).pow 3).const_mul d).div_const 6) using 1
        all_goals first | rfl | ring) hi] at m
    rw [Nat.cast_succ,Finset.sum_range_succ,← integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 j) (hc.intervalIntegrable j (j+1))]
    unfold d j at *
    linarith

theorem area {X : ℝ} (hx : 0 < X) : (∫ x in (0:ℝ)..X/π, height X x) = X^2/4 := by
  let f := fun x : ℝ => √(1-x^2)
  have c : Continuous f := by unfold f; fun_prop
  have sym := integral_comp_neg (a := (0:ℝ)) (b := 1) f
  simp only [neg_zero,show (fun x => f (-x)) = f by funext x; simp [f]] at sym
  have quarter : (∫ x in (0:ℝ)..1, f x) = π/4 := by
    have s := integral_add_adjacent_intervals (c.intervalIntegrable (-1) 0 (μ := volume))
      (c.intervalIntegrable 0 1)
    have h : (∫ x in (-1:ℝ)..1, f x) = π/2 := integral_sqrt_one_sub_sq
    linarith
  have u := smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1) (height X) (X/π)
  have sc : (fun x => height X (X/π*x)) = fun x => X*f x := by
    funext x
    unfold height f
    rw [show X^2-π^2*(X/π*x)^2 = X^2*(1-x^2) by field_simp,
      sqrt_mul (sq_nonneg X),sqrt_sq hx.le]
  rw [sc,mul_zero,mul_one,intervalIntegral.integral_const_mul,quarter,smul_eq_mul] at u
  rw [← u]
  field_simp

/-- A concrete replacement for b₀ in §2c. Equality at the cutoff adds zero. -/
theorem sixth {X : ℝ} (hx : 0 < X) (N : ℕ) (cut : X/π ≤ N) :
    X^2/4 + X/6 ≤ ∑ j ∈ Finset.range N, height X j := by
  have h := rectangles X N
  have e : height X N = 0 := by
    apply sqrt_eq_zero_of_nonpos
    have a := (div_le_iff₀ pi_pos).mp cut
    linarith only [pow_le_pow_left₀ hx.le a 2]
  have z : height X 0 = X := by simp [height,sqrt_sq hx.le]
  rw [e,z,sub_zero] at h
  rw [← area hx]
  exact le_trans (add_le_add
    (integral_mono_interval le_rfl (div_nonneg hx.le pi_pos.le) cut
      (Filter.Eventually.of_forall (fun x => sqrt_nonneg _))
      ((show Continuous (height X) by unfold height; fun_prop).intervalIntegrable _ _)) le_rfl) h

/-- For short cells, switch to the constant transverse mode below 1/2.
This avoids spending the sixth-mode estimate on the first integer loss. -/
theorem shortMixed {X ℓ n a : ℝ} (xp : 0 < X) (len : 512 ≤ ℓ) (span : 16/3 ≤ ℓ*X)
    (mean : a ≤ 1+1/65536)
    (low : X ≤ 1024 → ∃ (Y : ℝ) (N : ℕ), (1-1/65536)*X ≤ Y ∧ Y/π ≤ N ∧
      ℓ*(∑ j ∈ Finset.range N, height Y j) ≤ π*n+π+X)
    (high : 1024 ≤ X → a*ℓ*X^2/4 + ℓ*X/4 ≤ π*n+2*π*X) :
    a*ℓ*X^2/π + ℓ*X/10 ≤ 4*n := by
  have lp : 0 < ℓ := by linarith
  rw [← le_sub_iff_add_le,div_le_iff₀ pi_pos]
  have pi := mul_le_mul_of_nonneg_right pi_le_four (show 0 ≤ ℓ*X by positivity)
  rcases le_total X 1024 with l|h
  · obtain ⟨Y,N,y,cut,cnt⟩ := low l
    have lenX := mul_le_mul_of_nonneg_right len xp.le
    rcases le_total X (1/2) with tiny|large
    · have yp : 0 < Y := by linarith
      have np : 0 < N := by exact_mod_cast (div_pos yp pi_pos).trans_le cut
      have h0 := Finset.single_le_sum (f:=fun i : ℕ => height Y i)
        (fun i (_ : i ∈ Finset.range N) => sqrt_nonneg (Y^2-π^2*(i:ℝ)^2))
        (Finset.mem_range.mpr np)
      rw [show height Y (↑(0:ℕ)) = Y by simp [height,sqrt_sq yp.le]] at h0
      have gain : a*X^2 + 69*X/20 ≤ 4*Y := by
        linarith only [mul_le_mul_of_nonneg_right mean (sq_nonneg X),y,
          mul_le_mul_of_nonneg_right tiny xp.le,xp]
      linarith only [pi,cnt,pi_le_four,lenX,span,mul_le_mul_of_nonneg_left gain lp.le,
        mul_le_mul_of_nonneg_left h0 lp.le,xp]
    have s := sixth (show 0 < Y by linarith) N cut
    have ys := pow_le_pow_left₀ (show 0 ≤ (1-1/65536)*X by linarith) y 2
    have gain : a*X^2 + X/2 ≤ 4*(Y^2/4 + Y/6) := by
      linarith only [mul_le_mul_of_nonneg_right mean (sq_nonneg X),ys,y,
        mul_le_mul_of_nonneg_right l xp.le,xp]
    linarith only [pi,cnt,pi_le_four,large,lenX,mul_le_mul_of_nonneg_left gain lp.le,
      mul_le_mul_of_nonneg_left s lp.le]
  · linarith only [high h,pi,mul_le_mul_of_nonneg_right pi_le_four xp.le,
      mul_le_mul_of_nonneg_right len xp.le,xp]

/-- For scaled frequencies above 1/32768, one fixed length and dividend
suffice in both regimes. Inputs are the separated count inequalities.
Y is the scaled frequency at the minimum density. -/
theorem mixed {X ℓ n a : ℝ} (freq : 1/32768 ≤ X) (len : 2097152 ≤ ℓ)
    (mean : a ≤ 1+1/65536)
    (low : X ≤ 1024 → ∃ (Y : ℝ) (N : ℕ), (1-1/65536)*X ≤ Y ∧ Y/π ≤ N ∧
      ℓ*(∑ j ∈ Finset.range N, height Y j) ≤ π*n+π+X)
    (high : 1024 ≤ X → a*ℓ*X^2/4 + ℓ*X/4 ≤ π*n+2*π*X) :
    a*ℓ*X^2/π + ℓ*X/32 ≤ 4*n := by
  have xp : 0 < X := by linarith
  have span : 16/3 ≤ ℓ*X := by linarith [mul_le_mul_of_nonneg_right len xp.le]
  linarith only [span,shortMixed xp (by linarith : 512 ≤ ℓ) span mean low high]

/-- L₀ = 2²¹, h₀ = 2⁻⁴³. R is cell radius divided by 1−a_Mobius.
The affine intercept and every affine value are in the small band.
Use f ≥ 1/2 to convert absolute to relative area loss. -/
theorem cellConstants {R h g f : ℝ} (hr : 0 ≤ R) (scale : R ≤ 8388608*h)
    (thin : h ≤ 1/8796093022208)
    (aff : |g-1| ≤ 10*R+56*R^2) (minor : g ≤ f) (err : f-g ≤ 312*R^2) :
    |g-1| ≤ 1/65536 ∧ f-g ≤ 43910096366862336*h^2*f := by
  have r : R ≤ 1/1048576 := by linarith
  have a : |g-1| ≤ 1/65536 := by
    linarith [pow_le_pow_left₀ hr r 2]
  have half : 1/2 ≤ f := by linarith [(abs_le.mp a).1]
  refine ⟨a,?_⟩
  linarith only [err,pow_le_pow_left₀ hr scale 2,
    mul_le_mul_of_nonneg_left half (sq_nonneg h),sq_nonneg h]

/-- Explicit remaining dependence on the disk constant. No upper bound
on that constant, or spectral witness of Inputs, is presumed. -/
theorem cutoff {h y k C : ℝ} (hc : 1 ≤ C)
    (a : Thin.Inputs h y k C (1/32) 43910096366862336 (1/8796093022208))
    (large : C*(13525000000000000000*C^3)^18 ≤ 2*k) :
    Thin.volume h (y^11) < 4*k := by
  by_contra! bad
  let Y := 13525000000000000000*C^3
  have cp : 0 < C := by linarith
  have cube : C ≤ C^3 := by
    linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ C^2 from one_le_pow₀ hc) cp.le]
  have hy : 1 ≤ Y := by unfold Y; linarith
  have far : C ≤ 1/8796093022208*Y^4 := by
    have g : 8796093022208*C ≤ Y := by unfold Y; linarith
    linarith only [g,mul_le_mul_of_nonneg_left (show 1 ≤ Y^3 from one_le_pow₀ hy)
      (show 0 ≤ Y by linarith)]
  have near : 48*43910096366862336*C^3 < 5*(1/32)*Y := by
    unfold Y
    linarith only [show 0 < C^3 by positivity]
  exact (Thin.smallerBox a (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hy far near bad).2.not_ge large

end
end EccentricPolya.Rectangle
#print axioms EccentricPolya.Rectangle.sixth
#print axioms EccentricPolya.Rectangle.mixed
#print axioms EccentricPolya.Rectangle.cellConstants
#print axioms EccentricPolya.Rectangle.cutoff
#print axioms EccentricPolya.Rectangle.shortMixed

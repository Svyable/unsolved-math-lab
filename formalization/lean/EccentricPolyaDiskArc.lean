import EccentricPolyaDiskGrid
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot
set_option maxHeartbeats 3000000
variable {m n : ℕ} {x a b : ℝ}

theorem arcIntegral (ap : 0 < a) (le : a ≤ b) :
    (∫ t in (0:ℝ)..b, arc a t) = π*a^2/4 := by
  have c : Continuous (arc a) := by unfold arc; fun_prop
  have base := Rectangle.area (X:=π*a) (by positivity)
  rw [mul_div_cancel_left₀ _ pi_pos.ne'] at base
  have e : Rectangle.height (π*a) = fun t => π*arc a t := by
    funext t
    unfold Rectangle.height arc
    rw [show (π*a)^2-π^2*t^2 = π^2*(a^2-t^2) by ring,sqrt_mul (sq_nonneg π),sqrt_sq pi_pos.le]
  rw [e,intervalIntegral.integral_const_mul] at base
  have tail : (∫ t in a..b, arc a t) = 0 := by
    have w : (∫ t in a..b, arc a t) = ∫ _ in a..b, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le le] at ht
      exact sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ap.le ht.1 2))
    simpa using w
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 a) (c.intervalIntegrable a b),
    tail,add_zero]
  apply mul_left_cancel₀ pi_pos.ne'
  linarith only [base]

theorem arcRectangle (a : ℝ) (N : ℕ) :
    let S := ∑ j ∈ Finset.range N, arc a ((j:ℝ)+1)
    S ≤ (∫ t in (0:ℝ)..N, arc a t) ∧ (∫ t in (0:ℝ)..N, arc a t) ≤ S + arc a 0 - arc a N := by
  have c : Continuous (arc a) := by unfold arc; fun_prop
  have mono {t u : ℝ} (tp : 0 ≤ t) (tu : t ≤ u) : arc a u ≤ arc a t :=
    sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ tp tu 2) _)
  induction N with
  | zero => simp
  | succ n ih =>
    dsimp only at *
    have np : 0 ≤ (n:ℝ) := by positivity
    have z : (n:ℝ) ≤ n+1 := by linarith
    have l := integral_mono_on z (intervalIntegrable_const (c:=arc a (n+1)))
      (c.intervalIntegrable _ _ (μ:=volume)) (fun t ht => mono (np.trans ht.1) ht.2)
    have r := integral_mono_on z (c.intervalIntegrable _ _ (μ:=volume))
      (intervalIntegrable_const (c:=arc a n)) (fun t ht => mono np ht.1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at l r
    rw [Nat.cast_succ,Finset.sum_range_succ,← integral_add_adjacent_intervals
      (c.intervalIntegrable 0 n) (c.intervalIntegrable n (n+1))]
    constructor <;> linarith only [l,r,ih.1,ih.2]

theorem arcSum (ap : 0 < a) (le : a ≤ x) :
    let S := ∑ i : Sectors x, arc a (order x i)
    π*a^2/2-a ≤ S ∧ S ≤ π*a^2/2+a := by
  have b := arcRectangle a ⌈x⌉₊
  dsimp only at *
  have u := le.trans (Nat.le_ceil x)
  have z : arc a ⌈x⌉₊ = 0 :=
    sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ap.le u 2))
  have o : arc a 0 = a := by simp [arc,sqrt_sq ap.le]
  rw [arcIntegral ap u,z,o] at b
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [order,Fintype.card_unit,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_one,one_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_zero,o]
  rw [Fin.sum_univ_eq_sum_range (fun j => arc a ((j:ℝ)+1))]
  constructor <;> linarith only [b.1,b.2]

theorem sectorCard (xp : 1 ≤ x) : (Fintype.card (Sectors x):ℝ) ≤ 5*x := by
  have p : 0 ≤ x := by linarith
  simp only [Sectors,Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,Fintype.card_fin]
  push_cast
  linarith only [xp,Nat.ceil_lt_add_one p]

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.arcSum

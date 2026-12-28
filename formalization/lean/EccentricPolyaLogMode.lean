import EccentricPolyaLogIntegral
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot Filter Topology
set_option maxHeartbeats 3200000
variable {m n : ℕ} {x a b : ℝ}


theorem inactiveLength (xp : 0 < x) (le : x ≤ m) : actionLength x m = 0 := by
  have e : actionLength x m = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only [speed,arc]
    rw [sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (mul_nonneg ht.1 xp.le)
      ((mul_le_of_le_one_left xp.le ht.2).trans le) 2)),zero_div]
  simpa using e

theorem strictAction (xp : 0 < x) (target : (n:ℝ)*π + 2 < actionLength x m) :
    n ≤ modes m x := by
  have lt : (m:ℝ) < x := by
    by_contra! h
    rw [inactiveLength xp h] at target
    linarith [show 0 ≤ (n:ℝ)*π by positivity]
  have l := travelLong xp zero_lt_one le_rfl (m:=m) (by simpa using lt.le)
  simp [travel] at l
  let a := ((m:ℝ)+1)/x
  have ap : 0 < a := by unfold a; positivity
  have al : a < 1 := (div_lt_one xp).mpr (by linarith [show 0 ≤ (n:ℝ)*π by positivity])
  have eq : a*x = m+1 := div_mul_cancel₀ _ xp.ne'
  have ma : (m:ℝ) < a*x := by linarith
  apply annularTrial ap al ma
  have c : 1/(a*x) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  linarith only [travelLong xp ap al.le ma.le,eq,c,target]

theorem modeLower (xp : 0 < x) (m : ℕ) :
    actionLength x m ≤ ((modes m x:ℝ)+1)*π + 2 := by
  by_contra! h
  exact Nat.not_succ_le_self (modes m x) (strictAction (n:=modes m x+1) xp (by push_cast; exact h))

theorem innerFree (xp : 0 < x) (ap : 0 ≤ a) (al : a ≤ 1)
    (le : a*x ≤ m) : Pins x m 0 a 0 := by
  refine ⟨Empty,inferInstance,by simp,fun _ => 0,fun u v h i _ => ?_⟩
  have j := subdisk (densityInt (x:=x) h i) le_rfl ap al
  have w := integral_mono_on_of_le_Ioo ap (intervalIntegrable_const (c:=(0:ℝ))) j (by
    intro t ht
    have tp := ht.1
    have tx := (mul_le_mul_of_nonneg_right ht.2.le xp.le).trans le
    unfold density angular
    apply le_of_mul_le_mul_right _ tp
    rw [sub_mul,add_mul,div_mul_cancel₀ _ tp.ne']
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg tp.le xp.le) tx 2)
      (sq_nonneg (u t)),sq_nonneg (t*v t)])
  simpa using w

theorem Pins.lower {X : ℝ} (w : Pins X m a 1 n) (xp : 0 < x) (lt : x ≤ X)
    (ap : 0 < a) (al : a < 1) : Pins x m a 1 n := by
  obtain ⟨I,fi,ci,T,h⟩ := w
  refine ⟨I,fi,ci,T,fun u v r i pin => (h u v r i pin).trans ?_⟩
  apply integral_mono_on al.le (subdisk (densityInt r i) ap.le al.le le_rfl)
    (subdisk (densityInt r i) ap.le al.le le_rfl)
  intro s hs
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ xp.le lt 2)
    (mul_nonneg (ap.le.trans hs.1) (sq_nonneg _))) _

theorem nearTravel {X η : ℝ} (xp : 0 < x) (ap : 0 < a) (al : a < 1)
    (ep : 0 < η) (e : X^2 = x^2+η^2) (m : ℕ) :
    travel X m (log a) 0 ≤ actionLength x m + η*(0-log a) := by
  have lt := log_neg ap al
  have q := integral_mono_on lt.le ((potC X m).sqrt.intervalIntegrable _ _ (μ:=volume))
    (((potC x m).sqrt.intervalIntegrable _ _).add (intervalIntegrable_const (c:=η))) (by
      intro t ht
      apply le_of_sq_le_sq _ (show 0 ≤ √(pot x m t)+η by positivity)
      rw [sq_sqrt']
      have h : pot X m t ≤ pot x m t + η^2 := by
        unfold pot
        rw [mul_pow,e,mul_pow]
        have u : exp t ≤ 1 := Real.exp_le_one_iff.mpr ht.2
        linarith only [mul_le_mul_of_nonneg_right
          (show exp t^2 ≤ 1 from pow_le_one₀ (exp_pos t).le u) (sq_nonneg η)]
      apply max_le _ (sq_nonneg _)
      linarith only [h,show pot x m t ≤ √(pot x m t)^2 by rw [sq_sqrt']; exact le_max_left _ _,
        mul_nonneg ep.le (sqrt_nonneg (pot x m t))])
  rw [intervalIntegral.integral_add ((potC x m).sqrt.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at q
  have b := travelShort xp ap al.le m
  unfold travel at b ⊢
  linarith only [b,q]

/-- The forbidden core costs no rank. Approach the turning point
by increasing the comparison frequency, then discard the perturbation. -/
theorem modeUpper (xp : 0 < x) (mp : 0 < m) :
    (modes m x:ℝ)*π ≤ actionLength x m + π := by
  by_cases le : x ≤ m
  · rw [inactive xp.le le,inactiveLength xp le]
    simpa using pi_pos.le
  let a := m/x
  have ap : 0 < a := by unfold a; positivity
  have al : a < 1 := (div_lt_one xp).mpr (lt_of_not_ge le)
  have am : a*x = m := div_mul_cancel₀ _ xp.ne'
  by_contra! bad
  let D := (modes m x:ℝ)*π - (actionLength x m + π)
  have d : 0 < D := sub_pos.mpr bad
  have lp : 0 < 0-log a := sub_pos.mpr (log_neg ap al)
  let η := D/(2*(0-log a))
  have ep : 0 < η := by unfold η; positivity
  have cost : η*(0-log a) = D/2 := by unfold η; field_simp
  let X := √(x^2+η^2)
  have e : X^2 = x^2+η^2 := sq_sqrt (by positivity)
  have lt : x < X := by
    apply lt_of_pow_lt_pow_left₀ 2 (by unfold X; positivity)
    linarith [sq_pos_of_pos ep]
  have ma : (m:ℝ) < a*X := am.symm.trans_lt (mul_lt_mul_of_pos_left lt ap)
  have w := (annularPins ap al ma).lower xp lt.le ap al
  have j := ((innerFree xp ap.le al.le am.le).join w le_rfl ap.le al.le le_rfl).cap
  rw [zero_add] at j
  have t := nearTravel xp ap al ep e m
  rcases le_total (travel X m (log a) 0) 0 with h|h
  · have z : ⌈travel X m (log a) 0/π⌉₊ = 0 := Nat.ceil_eq_zero.mpr
      (div_nonpos_of_nonpos_of_nonneg h pi_pos.le)
    rw [z] at j
    have w0 : 0 ≤ travel X m (log a) 0 :=
      intervalIntegral.integral_nonneg (log_neg ap al).le (fun _ _ => sqrt_nonneg _)
    have j0 : modes m x = 0 := Nat.eq_zero_of_le_zero j
    unfold D at cost
    rw [j0,Nat.cast_zero] at cost
    linarith only [w0,t,cost,pi_pos,mul_pos ep lp]
  · have leq := (Nat.cast_le (α:=ℝ)).mpr j
    have q := leq.trans_lt (Nat.ceil_lt_add_one (div_nonneg h pi_pos.le))
    have u := (lt_div_iff₀ pi_pos).mp (show (modes m x:ℝ)-1 < travel X m (log a) 0/π
      by linarith only [q])
    unfold D at cost
    linarith only [t,cost,u,bad]

theorem zeroUpper (xp : 1 ≤ x) :
    (modes 0 x:ℝ)*π ≤ actionLength x 0 + 2*π := by
  have p : 0 < x := by linarith
  have nonneg : 0 ≤ actionLength x 0 :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht => div_nonneg (sqrt_nonneg _) ht.1
  rcases xp.eq_or_lt with e|lt
  · subst x
    have le := modeBound 0 (by norm_num : (0:ℝ) ≤ 1) 1 (by decide) (by norm_num)
    have u : (modes 0 1:ℝ) ≤ 1 := by exact_mod_cast le
    linarith only [nonneg,mul_le_mul_of_nonneg_right u pi_pos.le,pi_pos]
  let a := 1/x
  have ap : 0 < a := by unfold a; positivity
  have al : a < 1 := (div_lt_one p).mpr lt
  have w := annularPins (m:=0) ap al (show ((0:ℕ):ℝ) < a*x by push_cast; positivity)
  have l := innerPin p.le le_rfl ap al.le
    (by unfold a; rw [sub_zero,mul_one_div,div_self p.ne']) 0
  have j := (l.join w le_rfl ap.le al.le le_rfl).cap
  have nn : 0 ≤ travel x 0 (log a) 0 :=
    intervalIntegral.integral_nonneg (log_neg ap al).le (fun _ _ => sqrt_nonneg _)
  have le := (Nat.cast_le (α:=ℝ)).mpr j
  rw [Nat.cast_add,Nat.cast_one] at le
  have q := Nat.ceil_lt_add_one (div_nonneg nn pi_pos.le)
  have u := (lt_div_iff₀ pi_pos).mp (show (modes 0 x:ℝ)-2 < travel x 0 (log a) 0/π by
    linarith only [le,q])
  linarith only [u,travelShort p ap al.le 0]

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.modeLower
#print axioms EccentricPolya.Disk.modeUpper
#print axioms EccentricPolya.Disk.zeroUpper

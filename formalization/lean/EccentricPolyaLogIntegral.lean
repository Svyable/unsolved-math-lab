import EccentricPolyaLogTransfer
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot Filter Topology
set_option maxHeartbeats 3200000
variable {m n : ℕ} {x a b : ℝ}

def actionLength (x : ℝ) (m : ℕ) := ∫ t in (0:ℝ)..1, speed x m t

theorem speedBounds (xp : 0 ≤ x) (m : ℕ) {t : ℝ} (tp : 0 < t) :
    0 ≤ speed x m t ∧ speed x m t ≤ x := by
  dsimp only [speed,arc]
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ tp,mul_comm x]
  exact (sqrt_le_sqrt (sub_le_self ((t*x)^2) (sq_nonneg (m:ℝ)))).trans_eq (Real.sqrt_sq (mul_nonneg tp.le xp))

theorem speedInt (xp : 0 ≤ x) (m : ℕ) :
    IntervalIntegrable (speed x m) volume 0 1 := by
  apply (intervalIntegrable_const (c:=x)).mono_fun'
  · have e : Measurable (speed x m) := by unfold speed arc; fun_prop
    exact e.aestronglyMeasurable
  rw [uIoc_of_le zero_le_one]
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
    change ‖speed x m t‖ ≤ x
    rw [Real.norm_eq_abs,abs_of_nonneg (speedBounds xp m ht.1).1]
    exact (speedBounds xp m ht.1).2

theorem travelShort (xp : 0 < x) (ap : 0 < a) (al : a ≤ 1) (m : ℕ) :
    travel x m (log a) 0 ≤ actionLength x m := by
  rw [travelEq ap]
  unfold actionLength
  have i := speedInt xp.le m
  rw [← integral_add_adjacent_intervals (subdisk i le_rfl ap.le al) (subdisk i ap.le al le_rfl)]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ap.le (fun t ht =>
    div_nonneg (sqrt_nonneg _) ht.1))

theorem travelLong (xp : 0 < x) (ap : 0 < a) (al : a ≤ 1) (ma : (m:ℝ) ≤ a*x) :
    actionLength x m ≤ travel x m (log a) 0 + (a*x-m) := by
  rw [travelEq ap]
  unfold actionLength
  let l := m/x
  have lp : 0 ≤ l := by unfold l; positivity
  have la : l ≤ a := (div_le_iff₀ xp).mpr ma
  have lx : l*x = m := div_mul_cancel₀ _ xp.ne'
  have i := speedInt xp.le m
  have il := subdisk i le_rfl lp (la.trans al)
  have ir := subdisk i lp la al
  have z : (∫ t in (0:ℝ)..l, speed x m t) = 0 := by
    have e : (∫ t in (0:ℝ)..l, speed x m t) = ∫ _ in (0:ℝ)..l, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le lp]
      intro t ht
      have tx := (mul_le_mul_of_nonneg_right ht.2 xp.le).trans_eq lx
      dsimp only [speed,arc]
      rw [sqrt_eq_zero_of_nonpos (sub_nonpos.mpr
        (pow_le_pow_left₀ (mul_nonneg ht.1 xp.le) tx 2)),zero_div]
    simpa using e
  have q := integral_mono_on_of_le_Ioo la ir (intervalIntegrable_const (c:=x))
    (fun t ht => (speedBounds xp.le m (lp.trans_lt ht.1)).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at q
  rw [← integral_add_adjacent_intervals (subdisk i le_rfl ap.le al) (subdisk i ap.le al le_rfl),
    ← integral_add_adjacent_intervals il ir,z]
  linarith only [q,lx]

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.travelLong

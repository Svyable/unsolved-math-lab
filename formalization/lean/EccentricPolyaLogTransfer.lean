import EccentricPolyaLogMap
import EccentricPolyaLogWaves
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot Filter Topology
set_option maxHeartbeats 3200000
variable {m n : ℕ} {x a b : ℝ}

variable {u v : ℝ → ℝ}

def speed (x : ℝ) (m : ℕ) (s : ℝ) := arc (s*x) m / s

theorem travelEq (ap : 0 < a) (m : ℕ) (x : ℝ) :
    travel x m (log a) 0 = ∫ s in a..1, speed x m s := by
  have e := expSub (log a) 0 (speed x m)
  rw [exp_log ap,exp_zero] at e
  rw [← e]
  unfold travel
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [speed,pot,arc]
  rw [div_mul_cancel₀ _ (exp_pos t).ne']

theorem formEq (ap : 0 < a) (m : ℕ) (x : ℝ) (u v : ℝ → ℝ) :
    form (pot x m) (log a) 0 (u ∘ exp) (fun t => v (exp t)*exp t) =
      ∫ s in a..1, density m x u v s := by
  have e := expSub (log a) 0 (density m x u v)
  rw [exp_log ap,exp_zero] at e
  rw [← e]
  unfold form
  apply intervalIntegral.integral_congr
  intro t _
  simp only [density,angular,pot,Function.comp_apply]
  have p := exp_pos t
  field_simp
  ring

theorem inverseForm (ap : 0 < a) (m : ℕ) (x : ℝ) (u v : ℝ → ℝ) :
    (∫ s in a..1, density m x (u ∘ log) (fun t => v (log t)*t⁻¹) s) =
      form (pot x m) (log a) 0 u v := by
  rw [← formEq ap]
  unfold form
  apply intervalIntegral.integral_congr
  intro t _
  simp [Function.comp_def]

theorem annularPins (ap : 0 < a) (al : a < 1) (ma : (m:ℝ) < a*x) :
    Pins x m a 1 ⌈travel x m (log a) 0 / π⌉₊ := by
  have xp : 0 < x := pos_of_mul_pos_right ((Nat.cast_nonneg _).trans_lt ma) ap.le
  have lt := log_neg ap al
  have pos t (ht : t ∈ Icc (log a) 0) : 0 < pot x m t := by
    have h := exp_le_exp.mpr ht.1
    rw [exp_log ap] at h
    exact sub_pos.mpr (pow_lt_pow_left₀
      (ma.trans_le (mul_le_mul_of_nonneg_right h xp.le)) (Nat.cast_nonneg _) (by decide))
  obtain ⟨T,w⟩ := logPins xp lt pos
  refine ⟨Fin _,inferInstance,Fintype.card_fin _,exp ∘ T,?_⟩
  intro u v h _ pin
  have r := h.localAC a ap al.le
  have mem : Sobolev (exp (log a)) (exp 0) u v := by rwa [exp_log ap,exp_zero]
  have tr := pullSob lt (exp_lt_exp.mpr lt) (fun t _ => Real.hasDerivAt_exp t)
    continuous_exp.continuousOn (fun t _ => (exp_pos t).le) mem
  rw [← formEq ap]
  exact w _ _ tr pin

def backU {E : Type} [AddCommGroup E] [Module ℝ E] (F : E →ₗ[ℝ] ℝ → ℝ) :
    E →ₗ[ℝ] ℝ → ℝ where
  toFun z := F z ∘ log
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

def backV {E : Type} [AddCommGroup E] [Module ℝ E] (F : E →ₗ[ℝ] ℝ → ℝ) :
    E →ₗ[ℝ] ℝ → ℝ where
  toFun z t := F z (log t)*t⁻¹
  map_add' := by intros; funext; simp [add_mul]
  map_smul' := by intros; funext; simp [mul_assoc]

theorem annularTrial (ap : 0 < a) (al : a < 1) (ma : (m:ℝ) < a*x)
    (target : (n:ℝ)*π + 1/(a*x) < travel x m (log a) 0) : n ≤ modes m x := by
  have xp : 0 < x := pos_of_mul_pos_right ((Nat.cast_nonneg _).trans_lt ma) ap.le
  have lt := log_neg ap al
  have pos t (ht : t ∈ Icc (log a) 0) : 0 < pot x m t := by
    have h := exp_le_exp.mpr ht.1
    rw [exp_log ap] at h
    exact sub_pos.mpr (pow_lt_pow_left₀
      (ma.trans_le (mul_le_mul_of_nonneg_right h xp.le)) (Nat.cast_nonneg _) (by decide))
  obtain ⟨w⟩ := waves xp lt pos (by rwa [exp_log ap])
  obtain ⟨U,V,h⟩ := w.admissible (potC x m) le_rfl lt le_rfl
  have tr : Patch m x a 1 n := by
    refine ⟨Fin n,inferInstance,Fintype.card_fin _,
      backU (synth LinearMap.id U),backV (synth LinearMap.id V),?_⟩
    intro z
    let u := mix z U
    let v := mix z V
    obtain ⟨reg,e,neg⟩ := h z
    have d t (ht : t ∈ Icc a 1) := Real.hasDerivAt_log (ap.trans_le ht.1).ne'
    have cv : ContinuousOn (fun t : ℝ => t⁻¹) (Icc a 1) :=
      continuousOn_id.inv₀ (fun t ht => (ap.trans_le ht.1).ne')
    have pre : Sobolev (log a) (log 1) u v := by rw [log_one]; exact reg
    have sb := pullSob al (show log a < log 1 by rwa [log_one]) d cv
      (fun t ht => inv_nonneg.mpr (ap.le.trans ht.1)) pre
    have ang : ContinuousOn (angular m (u ∘ log)) (Icc a 1) :=
      (continuousOn_const.mul (sb.2.2.1.pow 2)).div continuousOn_id
        (fun t ht => (ap.trans_le ht.1).ne')
    refine ⟨⟨sb,(e rfl).1,?_,ang.intervalIntegrable_of_Icc al.le⟩,?_⟩
    · change u (log 1) = 0
      rw [log_one]; exact (e rfl).2
    intro nz
    exact (inverseForm ap m x u v).trans_lt (neg nz)
  simpa using ((emptyPatch m x 0 a).add tr ap.le al.le).realize

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.annularTrial
#print axioms EccentricPolya.Disk.annularPins

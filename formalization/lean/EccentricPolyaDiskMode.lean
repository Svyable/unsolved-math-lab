import EccentricPolyaRadialPin
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 2600000
variable {u v : ℝ → ℝ} {l b x : ℝ} {n : ℕ}

open Shoot
variable {m N : ℕ}

def angular (m : ℕ) (u : ℝ → ℝ) (s : ℝ) := (m:ℝ)^2*u s^2/s

def action (m : ℕ) (x : ℝ) (u v : ℝ → ℝ) :=
  (∫ s in (0:ℝ)..1, s*v s^2) + (∫ s in (0:ℝ)..1, angular m u s) -
    x^2*(∫ s in (0:ℝ)..1, s*u s^2)

def Space (m : ℕ) (x : ℝ) (n : ℕ) : Prop :=
  ∃ U V : Fin n → ℝ → ℝ, ∀ z : Fin n → ℝ,
    Radial (mix z U) (mix z V) ∧
    IntervalIntegrable (angular m (mix z U)) volume 0 1 ∧
    (z ≠ 0 → action m x (mix z U) (mix z V) < 0)

def modes (m : ℕ) (x : ℝ) := sSup {n | Space m x n}

theorem centrifugal (h : Radial u v) (i : IntervalIntegrable (angular m u) volume 0 1) :
    (m:ℝ)^2*(∫ s in (0:ℝ)..1, s*u s^2) ≤ ∫ s in (0:ℝ)..1, angular m u s := by
  rw [← intervalIntegral.integral_const_mul]
  apply integral_mono_on_of_le_Ioo zero_le_one (h.mass.const_mul _) i
  intro s hs
  unfold angular
  rw [le_div_iff₀ hs.1]
  linarith only [mul_le_mul_of_nonneg_right (show s^2 ≤ 1 from pow_le_one₀ hs.1.le hs.2.le)
    (show 0 ≤ (m:ℝ)^2*u s^2 by positivity)]

theorem inactive (xp : 0 ≤ x) (small : x ≤ m) : modes m x = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold modes
  apply csSup_le'
  rintro n ⟨U,V,H⟩
  by_contra! hn
  let z : Fin n → ℝ := fun _ => 1
  have nz : z ≠ 0 := fun e => one_ne_zero (congrFun e ⟨0,hn⟩ : (1:ℝ) = 0)
  obtain ⟨h,i,neg⟩ := H z
  have p (w : ℝ → ℝ) : 0 ≤ ∫ s in (0:ℝ)..1, s*w s^2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun s hs => mul_nonneg hs.1 (sq_nonneg _))
  specialize neg nz
  unfold action at neg
  linarith only [neg,centrifugal h i,p (mix z V),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ xp small 2) (p (mix z U))]

theorem grid (h : Radial u v) (np : 0 < N) (pin : ∀ j : Fin N, u ((j.val+1:ℝ)/N) = 0) :
    (N:ℝ)^2*(∫ s in (0:ℝ)..1, s*u s^2) ≤ (∫ s in (0:ℝ)..1, s*v s^2) := by
  let t (i : ℕ) := (i:ℝ)/N
  have mono : StrictMono t := fun i j ij =>
    div_lt_div_of_pos_right (by exact_mod_cast ij) (by positivity)
  have endp : t N = 1 := div_self (by positivity)
  have P (i : ℕ) (hi : i ≤ N) :
      (N:ℝ)^2*(∫ s in (0:ℝ)..t i, s*u s^2) ≤ (∫ s in (0:ℝ)..t i, s*v s^2) := by
    induction i with
    | zero => simp [t]
    | succ i ih =>
      have p : 0 ≤ t i := by unfold t; positivity
      have b := (mono.monotone hi).trans_eq endp
      have a := mono (Nat.lt_succ_self i)
      have q : u (t (i+1)) = 0 := by simpa [t] using pin ⟨i,hi⟩
      have step := mul_le_mul_of_nonneg_left (radialPin h p a b q) (sq_nonneg (N:ℝ))
      rw [← mul_assoc,← mul_pow,show (N:ℝ)*(t (i+1)-t i) = 1 by
        unfold t; push_cast; field_simp; ring,one_pow,one_mul] at step
      rw [← integral_add_adjacent_intervals (subdisk h.mass le_rfl p (a.le.trans b))
          (subdisk h.mass p a.le b),
        ← integral_add_adjacent_intervals (subdisk h.kinetic le_rfl p (a.le.trans b))
          (subdisk h.kinetic p a.le b),mul_add]
      exact add_le_add (ih (by omega)) step
  simpa only [endp] using P N le_rfl

theorem rankBound (np : 0 < N) (bound : x^2 ≤ (N:ℝ)^2 + (m:ℝ)^2)
    (w : Space m x n) : n ≤ N := by
  by_contra! big
  obtain ⟨U,V,H⟩ := w
  let P : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ) := {
    toFun := fun z j => mix z U ((j.val+1:ℝ)/N)
    map_add' := by intros; funext; simp [mix,add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; funext; simp [mix,Finset.mul_sum,mul_assoc] }
  obtain ⟨z,nz,k⟩ := Analytic.escape P (by
    simp only [Module.finrank_pi,Fintype.card_fin]; exact big)
  obtain ⟨h,i,neg⟩ := H z
  specialize neg nz
  unfold action at neg
  have p : 0 ≤ ∫ s in (0:ℝ)..1, s*mix z U s^2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun s hs => mul_nonneg hs.1 (sq_nonneg _))
  linarith only [neg,centrifugal h i,grid h np (fun j => congrFun k j),
    mul_le_mul_of_nonneg_right bound p]

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.inactive
#print axioms EccentricPolya.Disk.rankBound

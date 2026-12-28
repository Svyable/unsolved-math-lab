import EccentricPolyaRestriction
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot
set_option maxHeartbeats 3000000
variable {m n : ℕ} {x a b : ℝ}

def arc (u v : ℝ) := √(u^2-v^2)
def density (m : ℕ) (x : ℝ) (u v : ℝ → ℝ) (s : ℝ) :=
  s*v s^2 + angular m u s - x^2*(s*u s^2)

variable {u v : ℝ → ℝ}
theorem densityInt (h : Radial u v) (i : IntervalIntegrable (angular m u) volume 0 1) :
    IntervalIntegrable (density m x u v) volume 0 1 :=
  (h.kinetic.add i).sub (h.mass.const_mul _)

theorem evalAction (h : Radial u v) (i : IntervalIntegrable (angular m u) volume 0 1) :
    action m x u v = ∫ s in (0:ℝ)..1, density m x u v s := by
  unfold action density
  rw [intervalIntegral.integral_sub (h.kinetic.add i) (h.mass.const_mul _),
    intervalIntegral.integral_add h.kinetic i,intervalIntegral.integral_const_mul]

theorem flatPins (ab : a < b) {p : ℝ} (pp : 0 ≤ p) (k : ℕ)
    (cap : (b-a)*p ≤ k*π) :
    ∃ T : Fin k → ℝ, ∀ u v, Sobolev a b u v → (∀ i, u (T i) = 0) →
      0 ≤ form (fun _ => p^2) a b u v := by
  rcases pp.eq_or_lt with e|pos
  · subst p
    refine ⟨fun _ => a,fun u v _ _ => intervalIntegral.integral_nonneg ab.le ?_⟩
    intro t _
    simp [sq_nonneg]
  let s : Scale := ⟨fun _ => p,fun _ => 0,continuous_const,continuous_const,fun _ => pos⟩
  have fit : Fits s (fun _ => p^2) a b :=
    ⟨fun _ _ => rfl,fun t _ => by simpa [s] using hasDerivAt_const t p⟩
  let z : Shot s a b (π/2) 0 := ⟨fun t => π/2+(t-a)*p, by ring,fun t _ => by
    simpa [rhs,s] using ((((hasDerivAt_id' t).sub_const a).mul_const p).const_add (π/2))⟩
  obtain ⟨T,w⟩ := nodalPins ab continuous_const fit z (.inr rfl) k
    (by change π/2+(b-a)*p ≤ _; linarith only [cap])
  refine ⟨T,fun u v h pin => ?_⟩
  simpa only [add_zero] using w u v h (by intro e; linarith [pi_pos]) pin

def toll (x a b : ℝ) (m : ℕ) := ⌈(b-a)*(arc (b*x) m/a)/π⌉₊

theorem shellPins (ap : 0 < a) (ab : a < b) (hb : b ≤ 1) (x : ℝ) (m : ℕ) :
    ∃ T : Fin (toll x a b m) → ℝ, ∀ u v, Radial u v →
      IntervalIntegrable (angular m u) volume 0 1 → (∀ i, u (T i) = 0) →
      0 ≤ ∫ s in a..b, density m x u v s := by
  let p := arc (b*x) m/a
  have pp : 0 ≤ p := by unfold p arc; positivity
  obtain ⟨T,w⟩ := flatPins ab pp (toll x a b m) ((div_le_iff₀ pi_pos).mp (Nat.le_ceil _))
  refine ⟨T,?_⟩
  intro u v h i pin
  obtain ⟨iv,iq,cu,ft⟩ := h.localAC a ap (ab.le.trans hb)
  have inc : uIcc a b ⊆ uIcc a 1 := by
    rw [uIcc_of_le ab.le,uIcc_of_le (ab.le.trans hb)]; exact Icc_subset_Icc le_rfl hb
  have hc := cu.mono (Icc_subset_Icc (le_refl a) hb)
  have sb : Sobolev a b u v :=
    ⟨iv.mono_set inc,iq.mono_set inc,hc,fun t ht => ft t (Icc_subset_Icc le_rfl hb ht)⟩
  have z := mul_nonneg ap.le (w u v sb pin)
  unfold form at z
  rw [← intervalIntegral.integral_const_mul] at z
  apply z.trans
  apply integral_mono_on ab.le (((iq.mono_set inc).sub
    (((show ContinuousOn (fun t => u t^2) (Icc a b) from hc.pow 2).intervalIntegrable_of_Icc ab.le).const_mul (p^2))).const_mul a)
    (subdisk (densityInt h i) ap.le ab.le hb)
  intro t ht
  have tp := ap.trans_le ht.1
  have z1 : (b*x)^2-(m:ℝ)^2 ≤ (a*p)^2 := by
    unfold p arc
    rw [mul_div_cancel₀ _ ap.ne',sq_sqrt']
    exact le_max_left _ _
  have z2 : (t*x)^2-(m:ℝ)^2 ≤ t*a*p^2 := by
    linarith only [z1,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ tp.le ht.2 2) (sq_nonneg x),
      mul_le_mul_of_nonneg_right ht.1 (show 0 ≤ a*p^2 by positivity)]
  unfold density angular
  apply le_of_mul_le_mul_right _ tp
  rw [sub_mul,add_mul,div_mul_cancel₀ _ tp.ne']
  linarith only [mul_le_mul_of_nonneg_right z2 (sq_nonneg (u t)),
    mul_le_mul_of_nonneg_right ht.1 (show 0 ≤ t*v t^2 by positivity)]

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.shellPins

import EccentricPolyaFinite
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 2600000
variable {u v : ℝ → ℝ} {l b x : ℝ} {n : ℕ}

/-- Radial form domain, allowing a singularity at the origin. -/
structure Radial (u v : ℝ → ℝ) : Prop where
  localAC : ∀ a, 0 < a → a ≤ 1 → Shoot.Sobolev a 1 u v
  mass : IntervalIntegrable (fun s => s*u s^2) volume 0 1
  kinetic : IntervalIntegrable (fun s => s*v s^2) volume 0 1

theorem subdisk {f : ℝ → ℝ} (i : IntervalIntegrable f volume 0 1)
    (hl : 0 ≤ l) (lb : l ≤ b) (hb : b ≤ 1) : IntervalIntegrable f volume l b :=
  i.mono_set (by rw [uIcc_of_le lb,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hl hb)

/-- Use the outer endpoint of each radial interval, including the first
one touching the center. Only the weighted energy is needed there. -/
theorem radialPin (h : Radial u v) (hl : 0 ≤ l) (lb : l < b) (hb : b ≤ 1)
    (pin : u b = 0) :
    (∫ s in l..b, s*u s^2) ≤ (b-l)^2*(∫ s in l..b, s*v s^2) := by
  let J := ∫ s in l..b, s*v s^2
  have pt (a : ℝ) (ha : a ∈ Ioo l b) : a*u a^2 ≤ (b-l)*J := by
    have ap := hl.trans_lt ha.1
    have ab := ha.2.le
    obtain ⟨iv,_,_,ft⟩ := h.localAC a ap (ab.trans hb)
    have ia : IntervalIntegrable v volume a b :=
      iv.mono_set (by rw [uIcc_of_le ab,uIcc_of_le (ab.trans hb)]; exact Icc_subset_Icc le_rfl hb)
    have e : (∫ s in a..b, v s) = -u a := by linarith only [pin,ft b ⟨ab,hb⟩]
    have iw := subdisk h.kinetic ap.le ab hb
    have q := integral_mono_on ab (ia.const_mul (-2*(b-l)*a*u a))
      ((iw.const_mul ((b-l)^2)).add (intervalIntegrable_const (c:=a*u a^2)))
      (fun s hs => by
        linarith only [mul_nonneg ap.le (sq_nonneg ((b-l)*v s+u a)),
          mul_nonneg (sub_nonneg.mpr hs.1) (sq_nonneg ((b-l)*v s))])
    rw [intervalIntegral.integral_const_mul,e,intervalIntegral.integral_add
      (iw.const_mul _) intervalIntegrable_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul] at q
    have w : (∫ s in a..b, s*v s^2) ≤ J := by
      unfold J
      rw [← integral_add_adjacent_intervals (subdisk h.kinetic hl ha.1.le (ab.trans hb)) iw]
      exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ha.1.le
        (fun t ht => mul_nonneg (hl.trans ht.1) (sq_nonneg _)))
    apply le_of_mul_le_mul_left _ (sub_pos.mpr lb)
    linarith only [q,mul_le_mul_of_nonneg_left w (sq_nonneg (b-l)),
      mul_nonneg (sub_nonneg.mpr ha.1.le) (show 0 ≤ a*u a^2 by positivity)]
  have z := integral_mono_on_of_le_Ioo lb.le (subdisk h.mass hl lb.le hb)
    (intervalIntegrable_const (c:=(b-l)*J)) pt
  rw [intervalIntegral.integral_const,smul_eq_mul] at z
  change _ ≤ (b-l)^2*J
  linarith only [z]

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.radialPin

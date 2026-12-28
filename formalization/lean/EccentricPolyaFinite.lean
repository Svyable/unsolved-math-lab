import EccentricPolyaIndex
import EccentricPolyaBridge

noncomputable section
namespace EccentricPolya.Shoot
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 1600000
variable {a b l r M : ℝ} {u v q : ℝ → ℝ}

private theorem subint {f : ℝ → ℝ} (ab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (al : a ≤ l) (lr : l ≤ r) (rb : r ≤ b) : IntervalIntegrable f volume l r :=
  hf.mono_set (by rw [uIcc_of_le lr,uIcc_of_le ab]; exact Icc_subset_Icc al rb)

/-- A single pinned trace removes all negative directions on a short cell. -/
theorem pinned (h : Sobolev a b u v) (cq : Continuous q)
    (al : a ≤ l) (lr : l < r) (rb : r ≤ b) (zero : u l = 0)
    (mp : 0 ≤ M) (cap : ∀ t ∈ Icc a b, q t ≤ M)
    (size : M*(r-l)^2 ≤ 1) : 0 ≤ form q l r u v := by
  obtain ⟨iv,isq,cu,ft⟩ := h
  have ab := al.trans (lr.le.trans rb)
  have hi := subint ab isq al lr.le rb
  let J := ∫ t in l..r, v t ^ 2
  have jp : 0 ≤ J := intervalIntegral.integral_nonneg lr.le (fun _ _ => sq_nonneg _)
  have est (x : ℝ) (hx : x ∈ Icc l r) : u x ^ 2 ≤ (r-l)*J := by
    have xb := hx.2.trans rb
    have ix := subint ab iv al hx.1 xb
    have e : (∫ t in l..x, v t) = u x := by
      linarith only [integral_add_adjacent_intervals (subint ab iv le_rfl al (lr.le.trans rb)) ix,
        zero,ft l ⟨al,lr.le.trans rb⟩,ft x ⟨al.trans hx.1,xb⟩]
    have s := subint ab isq al hx.1 xb
    have w := integral_mono_on hx.1 (ix.const_mul (2*(r-l)*u x))
      ((s.const_mul ((r-l)^2)).add (intervalIntegrable_const (c := u x^2)))
      (fun t _ => by linarith only [sq_nonneg ((r-l)*v t-u x)])
    rw [intervalIntegral.integral_const_mul,e,intervalIntegral.integral_add
      (s.const_mul _) intervalIntegrable_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul] at w
    have y : (∫ t in l..x, v t^2) ≤ J := integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun t => sq_nonneg (v t)) hi
    apply le_of_mul_le_mul_left _ (sub_pos.mpr lr)
    linarith only [w,mul_le_mul_of_nonneg_left y (sq_nonneg (r-l)),
      mul_le_mul_of_nonneg_right hx.2 (sq_nonneg (u x))]
  have ci : IntervalIntegrable (fun t => q t*u t^2) volume l r :=
    (cq.continuousOn.mul ((cu.mono (Icc_subset_Icc al rb)).pow 2)).intervalIntegrable_of_Icc lr.le
  have upper := integral_mono_on lr.le ci (intervalIntegrable_const (c := M*((r-l)*J)))
    (fun t ht => mul_le_mul (cap t (Icc_subset_Icc al rb ht)) (est t ht) (sq_nonneg _) mp)
  rw [intervalIntegral.integral_const,smul_eq_mul] at upper
  unfold form
  rw [intervalIntegral.integral_sub hi ci,sub_nonneg]
  change _ ≤ J
  linarith only [upper,mul_le_mul_of_nonneg_right size jp]

theorem finiteIndex (ab : a < b) (cq : Continuous q) (D : Bool) :
    index D q a b ≠ ⊤ := by
  obtain ⟨C,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cq.continuousOn (s := Icc a b))
  obtain ⟨N,lt⟩ := exists_nat_gt (|C| *(b-a)^2+1)
  have np : 0 < (N:ℝ) := lt_trans (by positivity) lt
  let h := (b-a)/(N:ℝ)
  have hp : 0 < h := div_pos (sub_pos.mpr ab) np
  have small : |C| *h^2 ≤ 1 := by
    unfold h
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [sq_nonneg ((N:ℝ)-1/2)]
  let s (j : ℕ) := a+j*h
  have s0 : s 0 = a := by simp [s]
  have sn : s N = b := by unfold s h; field_simp; ring
  have mono : StrictMono s := by
    intro i j ij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast ij) hp) _
  have cap : index D q a b ≤ (N:ℕ∞) := by
    refine iSup_le fun n => iSup_le fun neg => ENat.natCast_le_natCast.mpr ?_
    by_contra! big
    obtain ⟨U,V,t⟩ := neg
    let P : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ) := {
      toFun := fun z i => mix z U (s i.val)
      map_add' := by intros; funext; simp [mix,add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; funext; simp [mix,Finset.mul_sum,mul_assoc] }
    obtain ⟨z,nz,k⟩ := Analytic.escape P (by
      simp only [Module.finrank_pi,Fintype.card_fin]; exact big)
    obtain ⟨hs,_,bad⟩ := t z
    have seg (i : ℕ) (hi : i < N) : 0 ≤ form q (s i) (s (i+1)) (mix z U) (mix z V) := by
      apply pinned hs cq (s0 ▸ mono.monotone (Nat.zero_le i)) (mono (Nat.lt_succ_self i))
        ((mono.monotone hi).trans_eq sn) (congrFun k ⟨i,hi⟩) (abs_nonneg C)
        (fun x hx => (le_abs_self _).trans ((bound x hx).trans (le_abs_self C)))
      rwa [show s (i+1)-s i = h by unfold s; push_cast; ring]
    have fi : IntervalIntegrable (fun x => mix z V x ^ 2 - q x * mix z U x ^ 2) volume a b :=
      hs.2.1.sub ((cq.continuousOn.mul (hs.2.2.1.pow 2)).intervalIntegrable_of_Icc ab.le)
    have all (j : ℕ) (hj : j ≤ N) : 0 ≤ form q a (s j) (mix z U) (mix z V) := by
      induction j with
      | zero => simp [form,s0]
      | succ i ih =>
        have ai : a ≤ s i := s0 ▸ mono.monotone (Nat.zero_le i)
        have jb := (mono.monotone hj).trans_eq sn
        have e := integral_add_adjacent_intervals
          (subint ab.le fi le_rfl ai ((mono.monotone (Nat.le_succ i)).trans jb))
          (subint ab.le fi ai (mono.monotone (Nat.le_succ i)) jb)
        unfold form
        rw [← e]
        exact add_nonneg (ih (by omega)) (seg i hj)
    exact (bad nz).not_ge (by simpa only [sn] using all N le_rfl)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top N) cap

/-- Sharp one-unit action error, without a finite-index or spectral premise. -/
theorem physicalC₀ (A B : ℝ) (ab : a < b) (D : Bool) :
    (∫ t in a..b, √(A+B*t))/π - 1 ≤
      ((index D (fun t => A+B*t) a b).toNat : ℝ) :=
  affineC₀ A B ab D (ENat.natCast_toNat (finiteIndex ab (by fun_prop) D)).symm.le

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.finiteIndex
#print axioms EccentricPolya.Shoot.physicalC₀

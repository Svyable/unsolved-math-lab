import EccentricPolyaDiskMode
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 2600000
variable {u v : ℝ → ℝ} {l b x : ℝ} {n : ℕ}

open Shoot
variable {m N : ℕ}

/-- Real polar separation. The constant angular sector occurs once.
Every positive angular sector has a sine and a cosine copy. -/
def count (x : ℝ) := modes 0 x + 2 * ∑ j ∈ Finset.range ⌈x⌉₊, modes (j+1) x

theorem bounded (m : ℕ) (x : ℝ) : BddAbove {n | Space m x n} := by
  obtain ⟨N,h⟩ := exists_nat_gt |x|
  have np : 0 < N := by exact_mod_cast (abs_nonneg x).trans_lt h
  refine ⟨N,fun n w => rankBound np ?_ w⟩
  linarith only [sq_abs x,pow_le_pow_left₀ (abs_nonneg x) h.le 2,sq_nonneg (m:ℝ)]

theorem monoMode (m : ℕ) {y : ℝ} (xp : 0 ≤ x) (xy : x ≤ y) :
    modes m x ≤ modes m y := by
  unfold modes
  apply csSup_le'
  rintro n ⟨U,V,w⟩
  apply le_csSup (bounded m y)
  refine ⟨U,V,fun z => ⟨(w z).1,(w z).2.1,fun nz => ?_⟩⟩
  have a := (w z).2.2 nz
  have p : 0 ≤ ∫ s in (0:ℝ)..1, s*mix z U s^2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun s hs => mul_nonneg hs.1 (sq_nonneg _))
  unfold action at *
  linarith only [a,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ xp xy 2) p]

theorem monotone {y : ℝ} (xp : 0 ≤ x) (xy : x ≤ y) : count x ≤ count y := by
  unfold count
  refine Nat.add_le_add (monoMode 0 xp xy) (Nat.mul_le_mul_left _ ?_)
  exact (Finset.sum_le_sum (s:=Finset.range ⌈x⌉₊) (fun j _ => monoMode (j+1) xp xy)).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.ceil_mono xy)))

theorem zeroMode (xp : 0 < x) : 1 ≤ modes 0 x := by
  apply le_csSup (bounded 0 x)
  refine ⟨fun _ _ => 1,fun _ _ => 0,?_⟩
  intro z
  have m : mix z (fun _ _ => 1) = fun _ => z 0 := by funext t; simp [mix]
  have v : mix z (fun _ _ => 0) = fun _ => 0 := by funext t; simp [mix]
  rw [m,v]
  refine ⟨⟨fun a _ _ => ?_,?_,?_⟩,?_,?_⟩
  · simp [Sobolev,continuousOn_const,intervalIntegrable_const]
  · exact (show Continuous (fun s : ℝ => s*z 0^2) by fun_prop).intervalIntegrable _ _
  · simp [intervalIntegrable_const]
  · rw [show angular 0 (fun _ => z 0) = fun _ => 0 by funext; simp [angular]]; exact intervalIntegrable_const
  intro nz
  have ne : z 0 ≠ 0 := fun e => nz (by funext i; rw [Subsingleton.elim i 0]; exact e)
  have p : 0 < ∫ s in (0:ℝ)..1, s*z 0^2 := by
    rw [intervalIntegral.integral_mul_const,integral_id]
    nlinarith [sq_pos_of_ne_zero ne]
  simpa [action,angular] using mul_pos (sq_pos_of_pos xp) p

theorem firstBand (xp : 0 < x) (sm : x ≤ 1) : count x = 1 := by
  have upper : modes 0 x ≤ 1 := by
    unfold modes
    apply csSup_le'
    intro n w
    apply rankBound (by decide : 0 < 1) _ (show Space 0 x n from w)
    simpa using (show x^2 ≤ 1 from pow_le_one₀ xp.le sm)
  unfold count
  rw [Finset.sum_eq_zero (fun j _ => inactive xp.le (show x ≤ ((j+1:ℕ):ℝ) by
    push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j])),mul_zero,add_zero]
  exact le_antisymm upper (zeroMode xp)

def error (x : ℝ) := 4*(count x:ℝ)-x^2-2*x

theorem smallError (xp : 0 ≤ x) (sm : x ≤ 1) : |error x| ≤ 4 := by
  unfold error
  rcases xp.eq_or_lt with e|p
  · subst x
    simp [count,inactive (x:=0) le_rfl (m:=0) (by simp)]
  rw [firstBand p sm,abs_le]
  push_cast
  constructor <;> linarith [sq_nonneg x,show x^2 ≤ 1 from pow_le_one₀ xp sm]

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.monotone
#print axioms EccentricPolya.Disk.firstBand
#print axioms EccentricPolya.Disk.smallError

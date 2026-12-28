import PolyaDiskMoments
import EccentricPolyaGram
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.IntervalCases

/-!
# Exact continuous meaning of the archived integer moment evaluator

The positive and negative natural fields store a signed scaled integral.
We prove every division in the recurrence is exact under its actual degree
and positive-center conditions. This bridges the continuous disk formula
to the existing verifier's computation, not just to a second rational
formula.
-/

noncomputable section
open scoped BigOperators
open Complex
namespace EccentricPolya.DiskMoments
open Trial

/-- Homogeneous rescaling of the actual shifted disk integral. -/
theorem normalized (q c R : ℝ) (i j : ℕ) (hq : 0 < q) (hR : 0 ≤ R) :
    (q : ℂ)^(i+j+2) * moment (c/q) (R/q) i j =
      ∑ t ∈ Finset.range (min i j+1), (Real.pi : ℂ) *
        (i.choose t : ℂ) * (j.choose t : ℂ) *
        (c : ℂ)^(i+j-2*t) * (R : ℂ)^(2*t+2)/(t+1) := by
  rw [translated (c/q) (R/q) i j (div_nonneg hR hq.le), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.mp ht
  have he : i+j-2*t+(2*t+2) = i+j+2 := by omega
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have ht0 : (t : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
  push_cast
  rw [← he, pow_add, div_pow, div_pow]
  field_simp [hq',ht0]

private theorem den_dvd (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 71) :
    n ∣ Trial.den := by
  interval_cases n <;> decide

/-- One exact *integer* summand at the archive's common scale. -/
def scaledTerm (i j c r t : ℕ) : ℕ :=
  (Trial.den/(t+1))*Trial.q^(68-i-j) * i.choose t * j.choose t *
    c^(i+j-2*t)*r^(2*t+2)

private theorem nextTerm (i j c r t : ℕ) (hc : 0 < c) (hd : i+j ≤ 68)
    (ht : t+1 ≤ min i j) :
    scaledTerm i j c r t * (i-t)*(j-t)*r*r / ((t+1)*(t+2)*c*c) =
      scaledTerm i j c r (t+1) := by
  have h1 : (t+1) ∣ Trial.den := den_dvd _ (by omega) (by omega)
  have h2 : (t+2) ∣ Trial.den := den_dvd _ (by omega) (by omega)
  have hpowC : c^(i+j-2*t) = c^(i+j-2*(t+1))*c*c := by
    rw [show i+j-2*t = (i+j-2*(t+1))+2 by omega, pow_add]
    ring
  have hpowR : r^(2*t+2)*r*r = r^(2*(t+1)+2) := by
    rw [show 2*(t+1)+2 = (2*t+2)+2 by omega, pow_add]
    ring
  apply Nat.div_eq_of_eq_mul_left (by positivity : 0 < (t+1)*(t+2)*c*c)
  unfold scaledTerm
  calc
    _ = (Trial.den/(t+1))*Trial.q^(68-i-j) *
        (i.choose t*(i-t))*(j.choose t*(j-t))*c^(i+j-2*t)*
        (r^(2*t+2)*r*r) := by ring
    _ = (Trial.den/(t+1)*(t+1))* (t+1) * Trial.q^(68-i-j) *
        i.choose (t+1) * j.choose (t+1) *
        (c^(i+j-2*(t+1))*c*c) * r^(2*(t+1)+2) := by
      rw [← Nat.choose_succ_right_eq i t, ← Nat.choose_succ_right_eq j t,
        hpowC,hpowR]
      ring
    _ = Trial.den * (t+1) * Trial.q^(68-i-j) * i.choose (t+1) *
        j.choose (t+1)*(c^(i+j-2*(t+1))*c*c)*r^(2*(t+1)+2) := by
      rw [Nat.div_mul_cancel h1]
    _ = _ := by
      conv_lhs => rw [← Nat.div_mul_cancel h2]
      ring

/-- The actual checker recursion is the exact finite sum, not truncated rationals. -/
private theorem series_exact (i j c r n t : ℕ) (hc : 0 < c) (hd : i+j ≤ 68)
    (ht : t+n ≤ min i j) :
    Trial.series i j c r n t (scaledTerm i j c r t) =
      ∑ k ∈ Finset.range (n+1), scaledTerm i j c r (t+k) := by
  induction n generalizing t with
  | zero => simp [Trial.series]
  | succ n ih =>
      rw [Trial.series, nextTerm i j c r t hc hd (by omega),
        ih (t+1) (by omega)]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      omega

private theorem termZero (i j c r : ℕ) :
    scaledTerm i j c r 0 = Trial.den*Trial.q^(68-i-j)*c^(i+j)*r*r := by
  simp [scaledTerm,pow_two]
  ring

/-- The negative field of the actual archived moment is an exact sum of integers. -/
theorem negativeField (i j c r : ℕ) (hc : 0 < c) (hd : i+j ≤ 68) :
    (Trial.moment i j c r).n =
      ∑ t ∈ Finset.range (min i j+1), scaledTerm i j c r t := by
  unfold Trial.moment
  rw [← termZero, series_exact i j c r (min i j) 0 hc hd (by simp)]
  simp

/-- The scale used by the archive exactly reconciles the actual normalized
translated integral and the integer recurrence. -/
theorem holeMomentScaled (i j c r : ℕ) (hc : 0 < c) (hd : i+j ≤ 68) :
    (Trial.unit : ℂ) * moment ((c : ℝ)/Trial.q) ((r : ℝ)/Trial.q) i j =
      (Real.pi : ℂ) * ((Trial.moment i j c r).n : ℂ) := by
  have hq : 0 < (Trial.q : ℝ) := by norm_num [Trial.q]
  have hscale : 70 = (68-i-j)+(i+j+2) := by omega
  rw [negativeField i j c r hc hd]
  unfold Trial.unit
  push_cast
  rw [hscale, pow_add]
  calc
    _ = (Trial.den : ℂ) * (Trial.q : ℂ)^(68-i-j) *
        ((Trial.q : ℂ)^(i+j+2) * moment ((c : ℝ)/Trial.q) ((r : ℝ)/Trial.q) i j) := by ring
    _ = _ := by
      have hn := normalized (Trial.q : ℝ) c r i j hq (by positivity)
      push_cast at hn
      rw [hn]
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.mem_range.mp ht
      have ht0 : (t : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
      have hdvd : t+1 ∣ Trial.den := den_dvd _ (by omega) (by omega)
      unfold scaledTerm
      push_cast
      rw [Nat.cast_div hdvd (by exact_mod_cast Nat.succ_ne_zero t : ((t+1 : ℕ) : ℂ) ≠ 0)]
      push_cast
      ring

private theorem outerScaled (i j : ℕ) (hd : i+j ≤ 68) :
    (Trial.unit : ℂ) * moment 0 1 i j =
      (Real.pi : ℂ) * ((Trial.moment i j 0 0).p : ℂ) := by
  rw [centered 1 i j (by norm_num)]
  unfold Trial.moment
  by_cases h : i=j
  · subst j
    have hi : i+1 ∣ Trial.den := den_dvd _ (by omega) (by omega)
    have hu : i+1 ∣ Trial.unit := dvd_mul_of_dvd_left hi _
    split_ifs with hdiag
    · simp only [Complex.ofReal_one, one_pow, mul_one]
      rw [Nat.cast_div hu (by exact_mod_cast Nat.succ_ne_zero i : ((i+1 : ℕ) : ℂ) ≠ 0)]
      push_cast
      ring
    · exact (hdiag rfl).elim
  · simp [h]

/-- End-to-end exact semantic identity of the signed archive moment. The
right-hand fields are exactly those of the existing Gram verifier. -/
theorem checkerMoment (i j c r : ℕ) (hc : 0 < c) (hd : i+j ≤ 68) :
    (Trial.unit : ℂ) * (moment 0 1 i j -
      moment ((c:ℝ)/Trial.q) ((r:ℝ)/Trial.q) i j) =
      (Real.pi : ℂ) * (((Trial.moment i j c r).p : ℂ) -
        ((Trial.moment i j c r).n : ℂ)) := by
  rw [mul_sub, outerScaled i j hd, holeMomentScaled i j c r hc hd, mul_sub]
  rfl

/-- The positive-center premise is essential for this particular integer
recurrence. At c=0 it drops a nonzero diagonal hole moment. -/
theorem zeroCenterControl :
    (Trial.moment 1 1 0 Trial.q).n = 0 ∧
      (Trial.unit:ℂ)*moment 0 1 1 1 ≠
        (Real.pi:ℂ)*((Trial.moment 1 1 0 Trial.q).n:ℂ) := by
  have hz : (Trial.moment 1 1 0 Trial.q).n = 0 := by
    simp [Trial.moment,Trial.series]
  refine ⟨hz,?_⟩
  have hu : (Trial.unit:ℂ) ≠ 0 := by exact_mod_cast (show Trial.unit ≠ 0 by decide)
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simpa [hz,centered 1 1 1 (by norm_num)] using
    mul_ne_zero hu (div_ne_zero hp (by norm_num : (2:ℂ) ≠ 0))

end EccentricPolya.DiskMoments

#print axioms EccentricPolya.DiskMoments.normalized
#print axioms EccentricPolya.DiskMoments.negativeField
#print axioms EccentricPolya.DiskMoments.holeMomentScaled
#print axioms EccentricPolya.DiskMoments.checkerMoment

#print axioms EccentricPolya.DiskMoments.zeroCenterControl

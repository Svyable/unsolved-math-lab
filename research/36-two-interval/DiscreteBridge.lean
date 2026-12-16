import Geometry
import IntervalCounting

namespace Erdos36.TwoIntervals

open Erdos36.IntervalCounting

/-- Canonical finite set with at most two integer intervals. -/
def aPoints (a b x y : Int) : List Int :=
  points x a.toNat ++ points (x+a+y) b.toNat

/-- The three complementary runs. -/
def bPoints (a b x y z : Int) : List Int :=
  (points 0 x.toNat ++ points (x+a) y.toNat) ++ points (x+a+y+b) z.toNat

def bInside (a b x y z t v : Int) : Bool :=
  inside t (x+t) v ||
    (inside (x+a+t) (x+a+y+t) v ||
      inside (x+a+y+b+t) (x+a+y+b+z+t) v)

/-- Count actual A points whose translate lies in the complementary finite set. -/
def discreteCorrelation (a b x y z t : Int) : Nat :=
  (aPoints a b x y).countP fun v => decide (v-t ∈ bPoints a b x y z)

def formulaCount (a b x y z t : Int) : Nat :=
  (aPoints a b x y).countP (bInside a b x y z t)

theorem aPoints_nodup (a b x y : Int)
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (hy : 0 ≤ y) :
    (aPoints a b x y).Nodup := by
  unfold aPoints
  apply List.nodup_append.mpr
  refine ⟨points_nodup _ _, points_nodup _ _, ?_⟩
  intro v hv w hw
  have hv' := (mem_points x a.toNat v).mp hv
  have hw' := (mem_points (x+a+y) b.toNat w).mp hw
  omega

theorem bPoints_nodup (a b x y z : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (_hz : 0 ≤ z) :
    (bPoints a b x y z).Nodup := by
  unfold bPoints
  apply List.nodup_append.mpr
  refine ⟨?_, points_nodup _ _, ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨points_nodup _ _, points_nodup _ _, ?_⟩
    intro v hv w hw
    have hv' := (mem_points 0 x.toNat v).mp hv
    have hw' := (mem_points (x+a) y.toNat w).mp hw
    omega
  · intro v hv w hw
    have hw' := (mem_points (x+a+y+b) z.toNat w).mp hw
    rcases List.mem_append.mp hv with hv | hv
    · have hv' := (mem_points 0 x.toNat v).mp hv
      omega
    · have hv' := (mem_points (x+a) y.toNat v).mp hv
      omega

theorem aPoints_length (a b x y : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((aPoints a b x y).length : Int) = a+b := by
  simp only [aPoints, List.length_append, points_length]
  omega

theorem bPoints_length (a b x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ((bPoints a b x y z).length : Int) = x+y+z := by
  simp only [bPoints, List.length_append, points_length]
  omega

/-- The B list is exactly the complement of A in the finite ambient interval. -/
theorem complementary_runs (a b x y z v : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hbal : a+b = x+y+z) :
    v ∈ bPoints a b x y z ↔ 0 ≤ v ∧ v < 2*(a+b) ∧ v ∉ aPoints a b x y := by
  simp only [aPoints, bPoints, List.mem_append, mem_points]
  omega

theorem bInside_iff (a b x y z t v : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    bInside a b x y z t v = true ↔ v-t ∈ bPoints a b x y z := by
  simp only [bInside, Bool.or_eq_true, inside, decide_eq_true_eq,
    bPoints, List.mem_append, mem_points]
  omega

theorem formulaCount_eq_discrete (a b x y z t : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    formulaCount a b x y z t = discreteCorrelation a b x y z t := by
  have hf : bInside a b x y z t = fun v => decide (v-t ∈ bPoints a b x y z) := by
    funext v
    cases h : bInside a b x y z t v with
    | false =>
        have hn : ¬ v-t ∈ bPoints a b x y z := by
          intro hm
          have hh := (bInside_iff a b x y z t v hx hy hz).mpr hm
          rw [h] at hh
          contradiction
        simp [hn]
    | true =>
        have hm := (bInside_iff a b x y z t v hx hy hz).mp h
        simp [hm]
  unfold formulaCount discreteCorrelation
  rw [hf]

theorem run_hits_eq_overlap (l len s e : Int) (hlen : 0 ≤ len) :
    ((points l len.toNat).countP (inside s e) : Int) = overlap l (l+len) s e := by
  change (hits l len.toNat s e : Int) = _
  rw [hits_eq_intersectionLength]
  have hc : (len.toNat : Int) = len := by omega
  rw [hc]
  unfold intersectionLength overlap
  rfl

theorem count_bInside (L : List Int) (a b x y z t : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) :
    L.countP (bInside a b x y z t) =
      L.countP (inside t (x+t)) +
      L.countP (inside (x+a+t) (x+a+y+t)) +
      L.countP (inside (x+a+y+b+t) (x+a+y+b+z+t)) := by
  unfold bInside
  apply countP_three_intervals <;> omega

/-- Definition-faithful bridge from the six interval lengths to finite point counting. -/
theorem discreteCorrelation_eq (a b x y z t : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (discreteCorrelation a b x y z t : Int) = correlation a b x y z t := by
  rw [← formulaCount_eq_discrete a b x y z t hx hy hz]
  unfold formulaCount aPoints
  rw [List.countP_append, count_bInside _ a b x y z t ha hb hy,
    count_bInside _ a b x y z t ha hb hy]
  simp only [Int.natCast_add]
  rw [run_hits_eq_overlap x a t (x+t) ha,
    run_hits_eq_overlap x a (x+a+t) (x+a+y+t) ha,
    run_hits_eq_overlap x a (x+a+y+b+t) (x+a+y+b+z+t) ha,
    run_hits_eq_overlap (x+a+y) b t (x+t) hb,
    run_hits_eq_overlap (x+a+y) b (x+a+t) (x+a+y+t) hb,
    run_hits_eq_overlap (x+a+y) b (x+a+y+b+t) (x+a+y+b+z+t) hb]
  unfold correlation
  omega

/-- A peak upper bound is witnessed by a genuine two-interval finite partition. -/
def HasTwoIntervalPeakBound (n m : Int) : Prop :=
  ∃ a b x y z : Int,
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
    a+b = n ∧ x+y+z = n ∧
    ∀ t : Int, (discreteCorrelation a b x y z t : Int) ≤ m

/-- Exact finite answer for every nonnegative integer n. -/
theorem exact_two_interval_peak (n m : Int) (hn : 0 ≤ n) :
    HasTwoIntervalPeakBound n m ↔ (3*n+6)/7 ≤ m := by
  constructor
  · rintro ⟨a,b,x,y,z,ha,hb,hx,hy,hz,han,hbn,hp⟩
    have hp' : ∀ t : Int, correlation a b x y z t ≤ m := by
      intro t
      rw [← discreteCorrelation_eq a b x y z t ha hb hx hy hz]
      exact hp t
    have h := all_correlation_lower a b x y z m ha hb hx hy hz (by omega) hp'
    omega
  · intro hm
    obtain ⟨a,b,x,y,z,ha,hab,hx,hy,hz,han,hbn,hp⟩ := optimal_construction n hn
    have hb : 0 ≤ b := by omega
    refine ⟨a,b,x,y,z,ha,hb,hx,hy,hz,han,hbn,?_⟩
    intro t
    rw [discreteCorrelation_eq a b x y z t ha hb hx hy hz]
    have ht := hp t
    omega

/-- Every admissible partition has an explicit integer shift attaining the lower bound. -/
theorem discrete_lower_witness (a b x y z : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hbal : a+b = x+y+z) :
    ∃ t : Int, (3*(a+b)+6)/7 ≤ (discreteCorrelation a b x y z t : Int) := by
  classical
  by_cases h : ∃ t : Int, (3*(a+b)+6)/7 ≤ (discreteCorrelation a b x y z t : Int)
  · exact h
  · have hp : ∀ t : Int, (discreteCorrelation a b x y z t : Int) ≤ (3*(a+b)+6)/7-1 := by
      intro t
      have ht : ¬ (3*(a+b)+6)/7 ≤ (discreteCorrelation a b x y z t : Int) := by
        intro ht
        exact h ⟨t,ht⟩
      omega
    have hf : HasTwoIntervalPeakBound (a+b) ((3*(a+b)+6)/7-1) :=
      ⟨a,b,x,y,z,ha,hb,hx,hy,hz,rfl,hbal.symm,hp⟩
    have hc := (exact_two_interval_peak (a+b) ((3*(a+b)+6)/7-1) (by omega)).mp hf
    omega

#print axioms aPoints_nodup
#print axioms bPoints_nodup
#print axioms aPoints_length
#print axioms bPoints_length
#print axioms complementary_runs
#print axioms bInside_iff
#print axioms discreteCorrelation_eq
#print axioms exact_two_interval_peak
#print axioms discrete_lower_witness

end Erdos36.TwoIntervals

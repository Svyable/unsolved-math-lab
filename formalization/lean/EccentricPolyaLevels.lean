import EccentricPolyaRingWindow
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

variable {d r x : ℝ} {k : ℕ}

namespace Coordinates
variable (c : Coordinates d r)

/-- The inverse of the strict variational count. An index k requests
at least k+1 independent columns, so repeated levels retain multiplicity. -/
def levels (k : ℕ) : Set ℝ :=
  {value | ∃ y : ℝ, 0 < y ∧ value = y^2 ∧ (k:ℕ∞) < c.neumannIndex y}

def mu (k : ℕ) := sInf (c.levels k)

theorem boundedLevels (k : ℕ) : BddBelow (c.levels k) := by
  refine ⟨0,?_⟩
  rintro z ⟨y,_,rfl,_⟩
  exact sq_nonneg y

theorem inLevels (xp : 0 < x) {n : ℕ} (tr : c.TrialDimension x n) (lt : k < n) :
    x^2 ∈ c.levels k :=
  ⟨x,xp,rfl,lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr lt)
    (le_iSup_of_le n (le_iSup_of_le tr le_rfl))⟩

theorem allLevels (thin : 1-r ≤ 1/8) (k : ℕ) : (c.levels k).Nonempty := by
  let y := 4*((k:ℝ)+1)
  have yp : 0 < y := by unfold y; positivity
  obtain ⟨n,w,b⟩ := c.angularTrials thin yp
  have kn : k < n := by
    have p := mul_le_mul_of_nonneg_right pi_le_four
      (show 0 ≤ (n:ℝ)+1 by positivity)
    apply Nat.cast_lt (α:=ℝ) |>.mp
    unfold y at b
    linarith only [b,p,Nat.cast_nonneg (α:=ℝ) k]
  exact ⟨_,c.inLevels yp (c.injectTrials w) kn⟩

theorem monoMu (thin : 1-r ≤ 1/8) : Monotone c.mu := by
  intro i j le
  refine csInf_le_csInf (c.boundedLevels i) (c.allLevels thin j) ?_
  rintro z ⟨y,yp,e,lt⟩
  exact ⟨y,yp,e,lt_of_le_of_lt (ENat.natCast_le_natCast.mpr le) lt⟩

theorem constantZero : c.mu 0 = 0 := by
  have hit (y : ℝ) (p : 0 < y) : y^2 ∈ c.levels 0 :=
    c.inLevels p (c.injectTrials (c.constantMode p)) zero_lt_one
  apply le_antisymm
  · by_contra! h
    have e := csInf_le (c.boundedLevels 0) (hit (√(c.mu 0/2)) (sqrt_pos.mpr (half_pos h)))
    rw [sq_sqrt (half_pos h).le] at e
    change c.mu 0 ≤ _ at e
    linarith
  · apply le_csInf ⟨_,hit 1 one_pos⟩
    rintro z ⟨y,_,rfl,_⟩
    exact sq_nonneg _

end Coordinates

/-- At the Pólya threshold, move down by a fixed frequency increment.
The remaining strict dimension surplus precludes equality. -/
theorem belowBarrier (hr : 0 < r) (inside : |d| < 1-r) (kp : 1 ≤ k)
    (xp : 0 < x) (barrier : (1-r^2)*x^2 = 4*k)
    (range : (1-r ≤ 1/8 ∧ (1-r)*x ≤ 1/4) ∨
      (1-r ≤ 1/1100000000 ∧ 43333222400*(1-r)^3*x ≤ 1)) :
    Nonempty (Coordinates d r) ∧ ∀ c : Coordinates d r,
      ((k:ℕ∞) < c.neumannIndex (x-1/2048)) ∧
      c.mu k ≤ (x-1/2048)^2 ∧ (1-r^2)*c.mu k < 4*k := by
  have hp := (abs_nonneg d).trans_lt inside
  have ap : 0 < 1-r^2 := by nlinarith
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast kp
  have x1 : 1 ≤ x := by
    by_contra! h
    linarith only [barrier,k1,pow_le_pow_left₀ xp.le h.le 2,sq_nonneg (r*x)]
  let y := x-1/2048
  have yp : 0 < y := by unfold y; linarith
  have yx : y < x := by unfold y; linarith
  have e : 4*k < (1-r^2)*y^2+y/512 := by
    have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yp.le yx.le 2) (sq_nonneg r)
    unfold y at *
    linarith only [barrier,w,x1]
  obtain ⟨ex,hit⟩ := fullWindow hr inside yp (by
    rcases range with h|h
    · exact Or.inl ⟨h.1,(mul_le_mul_of_nonneg_left yx.le hp.le).trans h.2⟩
    · exact Or.inr ⟨h.1,(mul_le_mul_of_nonneg_left yx.le (by positivity)).trans h.2⟩)
  refine ⟨ex,?_⟩
  intro c
  obtain ⟨n,tr,le,gain⟩ := hit c
  have lt : k < n := Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [e,gain])
  have upper : c.mu k ≤ y^2 := csInf_le (c.boundedLevels _) (c.inLevels yp tr lt)
  refine ⟨(ENat.natCast_lt_natCast.mpr lt).trans_le le,upper,?_⟩
  rw [← barrier]
  exact mul_lt_mul_of_pos_left (upper.trans_lt (pow_lt_pow_left₀ yx yp.le (by decide))) ap

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.Coordinates.allLevels
#print axioms EccentricPolya.Ring.Coordinates.monoMu
#print axioms EccentricPolya.Ring.Coordinates.constantZero
#print axioms EccentricPolya.Ring.belowBarrier

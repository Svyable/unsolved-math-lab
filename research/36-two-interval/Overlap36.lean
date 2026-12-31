import Lean

namespace Erdos36.TwoIntervals

/-- Integer cardinality of the intersection of two half-open intervals. -/
@[irreducible] def overlap (l r s e : Int) : Int := max 0 (min r e - max l s)

/-- Six geometrically witnessed inequalities force the sharp lower bound. -/
theorem six_witness_lower (a b x y z m : Int)
    (ha : 0 ≤ a) (hb : a ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hbal : a + b = x + y + z)
    (h1 : min b x ≤ m) (h2 : min b y ≤ m) (h3 : min b z ≤ m)
    (h4 : min (x + y) (b - a) ≤ m)
    (h5 : min a y + min a x ≤ m)
    (h6 : min a y + min a z ≤ m) :
    3 * (a+b) ≤ 7 * m := by
  omega

/-- Below N/2, every width is confined to an explicit interval. -/
theorem six_witness_stability (a b x y z m : Int)
    (ha : 0 ≤ a) (hb : a ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hbal : a + b = x + y + z)
    (h1 : min b x ≤ m) (h2 : min b y ≤ m) (h3 : min b z ≤ m)
    (h4 : min (x + y) (b - a) ≤ m)
    (h5 : min a y + min a x ≤ m)
    (h6 : min a y + min a z ≤ m)
    (hsmall : 2*m < a+b) :
    a+b-2*m ≤ y ∧ 2*y ≤ 3*m-(a+b) ∧
      a+b-m ≤ 2*a ∧ a ≤ 3*m-(a+b) ∧
      3*(a+b)-5*m ≤ 2*x ∧ x ≤ m ∧
      3*(a+b)-5*m ≤ 2*z ∧ z ≤ m := by
  have hx' : x ≤ m := by omega
  have hy' : y ≤ m := by omega
  have hz' : z ≤ m := by omega
  have ha' : a+b-m ≤ 2*a := by omega
  have hay : a+y ≤ m := by omega
  omega

/-- Exact equality fixes the run lengths, after orienting the shorter A interval first. -/
theorem six_witness_equality (a b x y z m : Int)
    (ha : 0 ≤ a) (hb : a ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hbal : a + b = x + y + z)
    (h1 : min b x ≤ m) (h2 : min b y ≤ m) (h3 : min b z ≤ m)
    (h4 : min (x + y) (b - a) ≤ m)
    (h5 : min a y + min a x ≤ m)
    (h6 : min a y + min a z ≤ m)
    (heq : 7*m = 3*(a+b)) :
    7*a = 2*(a+b) ∧ 7*b = 5*(a+b) ∧
      7*x = 3*(a+b) ∧ 7*y = a+b ∧ 7*z = 3*(a+b) := by
  by_cases hzero : a+b = 0
  · omega
  · have hsmall : 2*m < a+b := by omega
    have h := six_witness_stability a b x y z m ha hb hx hy hz hbal h1 h2 h3 h4 h5 h6 hsmall
    omega

/-- Runs are B_x, A_a, B_y, A_b, B_z; the second partition is translated by t. -/
def correlation (a b x y z t : Int) : Int :=
  overlap x (x+a) t (x+t) +
  overlap x (x+a) (x+a+t) (x+a+y+t) +
  overlap x (x+a) (x+a+y+b+t) (x+a+y+b+z+t) +
  overlap (x+a+y) (x+a+y+b) t (x+t) +
  overlap (x+a+y) (x+a+y+b) (x+a+t) (x+a+y+t) +
  overlap (x+a+y) (x+a+y+b) (x+a+y+b+t) (x+a+y+b+z+t)

theorem overlap_nonneg (l r s e : Int) : 0 ≤ overlap l r s e := by
  unfold overlap
  omega

theorem overlap_le_left {l r s e : Int} (h : l ≤ r) : overlap l r s e ≤ r-l := by
  unfold overlap
  omega

theorem overlap_le_right {l r s e : Int} (h : s ≤ e) : overlap l r s e ≤ e-s := by
  unfold overlap
  omega

theorem overlap_le_cross1 {l r s e : Int} (h : s ≤ r) : overlap l r s e ≤ r-s := by
  unfold overlap
  omega

theorem overlap_le_cross2 {l r s e : Int} (h : l ≤ e) : overlap l r s e ≤ e-l := by
  unfold overlap
  omega

theorem overlap_zero1 {l r s e : Int} (h : r ≤ s) : overlap l r s e = 0 := by
  unfold overlap
  omega

theorem overlap_zero2 {l r s e : Int} (h : e ≤ l) : overlap l r s e = 0 := by
  unfold overlap
  omega

def constructionCorrelation (m y t : Int) : Int :=
  overlap m (2*m-y) t (m+t) +
  overlap m (2*m-y) (2*m-y+t) (2*m+t) +
  overlap m (2*m-y) (3*m+2*y+t) (4*m+2*y+t) +
  overlap (2*m) (3*m+2*y) t (m+t) +
  overlap (2*m) (3*m+2*y) (2*m-y+t) (2*m+t) +
  overlap (2*m) (3*m+2*y) (3*m+2*y+t) (4*m+2*y+t)

theorem construction_transport (m y t : Int) :
    correlation (m-y) (m+2*y) m y m t = constructionCorrelation m y t := by
  have e1 : m + (m-y) = 2*m-y := by omega
  have e2 : m + (m-y) + y = 2*m := by omega
  have e3 : m + (m-y) + y + (m+2*y) = 3*m+2*y := by omega
  have e4 : m + (m-y) + y + (m+2*y) + m = 4*m+2*y := by omega
  unfold correlation constructionCorrelation
  simp only [e4]
  simp only [e3]
  simp only [e2]
  simp only [e1]

theorem construction_pos (m y t : Int) (hy : 0 ≤ y) (hmy : 3*y ≤ m) (ht : 0 ≤ t) :
    constructionCorrelation m y t ≤ m := by
  have z2 : overlap m (2*m-y) (2*m-y+t) (2*m+t) = 0 := overlap_zero1 (by omega)
  have z3 : overlap m (2*m-y) (3*m+2*y+t) (4*m+2*y+t) = 0 := overlap_zero1 (by omega)
  have z6 : overlap (2*m) (3*m+2*y) (3*m+2*y+t) (4*m+2*y+t) = 0 := overlap_zero1 (by omega)
  unfold constructionCorrelation
  rw [z2, z3, z6]
  have b5 : overlap (2*m) (3*m+2*y) (2*m-y+t) (2*m+t) ≤ y := by
    have := @overlap_le_right (2*m) (3*m+2*y) (2*m-y+t) (2*m+t) (by omega)
    omega
  by_cases h1 : t ≤ m
  · have z4 : overlap (2*m) (3*m+2*y) t (m+t) = 0 := overlap_zero2 (by omega)
    have b1 := @overlap_le_left m (2*m-y) t (m+t) (by omega)
    omega
  · by_cases h2 : t ≤ 2*m-y
    · have b1 := @overlap_le_cross1 m (2*m-y) t (m+t) (by omega)
      have b4 := @overlap_le_cross2 (2*m) (3*m+2*y) t (m+t) (by omega)
      omega
    · have z1 : overlap m (2*m-y) t (m+t) = 0 := overlap_zero1 (by omega)
      by_cases h3 : t ≤ m+3*y
      · have b4 := @overlap_le_cross2 (2*m) (3*m+2*y) t (m+t) (by omega)
        have b5' := @overlap_le_cross1 (2*m) (3*m+2*y) (2*m-y+t) (2*m+t) (by omega)
        omega
      · have z5 : overlap (2*m) (3*m+2*y) (2*m-y+t) (2*m+t) = 0 := overlap_zero1 (by omega)
        have b4 := @overlap_le_right (2*m) (3*m+2*y) t (m+t) (by omega)
        omega

theorem construction_neg (m y t : Int) (hy : 0 ≤ y) (hmy : 3*y ≤ m) (ht : t ≤ 0) :
    constructionCorrelation m y t ≤ m := by
  have z1 : overlap m (2*m-y) t (m+t) = 0 := overlap_zero2 (by omega)
  have z4 : overlap (2*m) (3*m+2*y) t (m+t) = 0 := overlap_zero2 (by omega)
  have z5 : overlap (2*m) (3*m+2*y) (2*m-y+t) (2*m+t) = 0 := overlap_zero2 (by omega)
  unfold constructionCorrelation
  rw [z1, z4, z5]
  by_cases h1 : -t ≤ m
  · have z3 : overlap m (2*m-y) (3*m+2*y+t) (4*m+2*y+t) = 0 := overlap_zero1 (by omega)
    have b2 := @overlap_le_cross2 m (2*m-y) (2*m-y+t) (2*m+t) (by omega)
    have b6 := @overlap_le_cross1 (2*m) (3*m+2*y) (3*m+2*y+t) (4*m+2*y+t) (by omega)
    omega
  · have z2 : overlap m (2*m-y) (2*m-y+t) (2*m+t) = 0 := overlap_zero2 (by omega)
    by_cases h2 : -t ≤ m+3*y
    · have z3 : overlap m (2*m-y) (3*m+2*y+t) (4*m+2*y+t) = 0 := overlap_zero1 (by omega)
      have b6 := @overlap_le_right (2*m) (3*m+2*y) (3*m+2*y+t) (4*m+2*y+t) (by omega)
      omega
    · by_cases h3 : -t ≤ 2*m+2*y
      · have b3 := @overlap_le_cross1 m (2*m-y) (3*m+2*y+t) (4*m+2*y+t) (by omega)
        have b6 := @overlap_le_cross2 (2*m) (3*m+2*y) (3*m+2*y+t) (4*m+2*y+t) (by omega)
        omega
      · have z6 : overlap (2*m) (3*m+2*y) (3*m+2*y+t) (4*m+2*y+t) = 0 := overlap_zero2 (by omega)
        have b3 := @overlap_le_left m (2*m-y) (3*m+2*y+t) (4*m+2*y+t) (by omega)
        omega

theorem construction_upper (m y t : Int) (hy : 0 ≤ y) (hmy : 3*y ≤ m) :
    correlation (m-y) (m+2*y) m y m t ≤ m := by
  rw [construction_transport]
  by_cases ht : 0 ≤ t
  · exact construction_pos m y t hy hmy ht
  · exact construction_neg m y t hy hmy (by omega)

theorem centered_upper (n x z m t : Int)
    (_hn : 0 ≤ n) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxm : x ≤ m) (hzm : z ≤ m) :
    correlation 0 n x 0 z t ≤ m := by
  have z1 : overlap x (x+0) t (x+t) = 0 := by
    have := @overlap_le_left x (x+0) t (x+t) (by omega)
    have := overlap_nonneg x (x+0) t (x+t)
    omega
  have z2 : overlap x (x+0) (x+0+t) (x+0+0+t) = 0 := by
    have := @overlap_le_left x (x+0) (x+0+t) (x+0+0+t) (by omega)
    have := overlap_nonneg x (x+0) (x+0+t) (x+0+0+t)
    omega
  have z3 : overlap x (x+0) (x+0+0+n+t) (x+0+0+n+z+t) = 0 := by
    have := @overlap_le_left x (x+0) (x+0+0+n+t) (x+0+0+n+z+t) (by omega)
    have := overlap_nonneg x (x+0) (x+0+0+n+t) (x+0+0+n+z+t)
    omega
  have z5 : overlap (x+0+0) (x+0+0+n) (x+0+t) (x+0+0+t) = 0 := by
    have := @overlap_le_right (x+0+0) (x+0+0+n) (x+0+t) (x+0+0+t) (by omega)
    have := overlap_nonneg (x+0+0) (x+0+0+n) (x+0+t) (x+0+0+t)
    omega
  unfold correlation
  rw [z1, z2, z3, z5]
  by_cases ht : 0 ≤ t
  · have z6 : overlap (x+0+0) (x+0+0+n) (x+0+0+n+t) (x+0+0+n+z+t) = 0 := overlap_zero1 (by omega)
    have b4 := @overlap_le_right (x+0+0) (x+0+0+n) t (x+t) (by omega)
    omega
  · have z4 : overlap (x+0+0) (x+0+0+n) t (x+t) = 0 := overlap_zero2 (by omega)
    have b6 := @overlap_le_right (x+0+0) (x+0+0+n) (x+0+0+n+t) (x+0+0+n+z+t) (by omega)
    omega

/-- An extremal five-run partition exists for every nonnegative integer N. -/
theorem optimal_construction (n : Int) (hn : 0 ≤ n) :
    ∃ a b x y z : Int, 0 ≤ a ∧ a ≤ b ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      a+b=n ∧ x+y+z=n ∧
      ∀ t : Int, correlation a b x y z t ≤ (3*n+6)/7 := by
  let m := (3*n+6)/7
  have hm : 0 ≤ m := by dsimp [m]; omega
  by_cases h : 2*m ≤ n
  · let y := n-2*m
    have hy : 0 ≤ y := by dsimp [y]; omega
    have hmy : 3*y ≤ m := by dsimp [y,m]; omega
    refine ⟨m-y, m+2*y, m, y, m, ?_, ?_, hm, hy, hm, ?_, ?_, ?_⟩
    · omega
    · omega
    · dsimp [y]; omega
    · dsimp [y]; omega
    · intro t
      exact construction_upper m y t hy hmy
  · refine ⟨0, n, n/2, 0, n-n/2, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    intro t
    exact centered_upper n (n/2) (n-n/2) m t hn (by omega) (by omega) (by omega) (by omega)

#print axioms six_witness_lower
#print axioms six_witness_stability
#print axioms six_witness_equality
#print axioms construction_upper
#print axioms centered_upper
#print axioms optimal_construction

end Erdos36.TwoIntervals

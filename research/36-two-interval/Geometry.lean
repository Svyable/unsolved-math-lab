import Overlap36

namespace Erdos36.TwoIntervals

theorem correlation_ge_four (a b x y z t : Int) :
    overlap (x+a+y) (x+a+y+b) t (x+t) ≤ correlation a b x y z t := by
  have h1 := overlap_nonneg x (x+a) t (x+t)
  have h2 := overlap_nonneg x (x+a) (x+a+t) (x+a+y+t)
  have h3 := overlap_nonneg x (x+a) (x+a+y+b+t) (x+a+y+b+z+t)
  have h5 := overlap_nonneg (x+a+y) (x+a+y+b) (x+a+t) (x+a+y+t)
  have h6 := overlap_nonneg (x+a+y) (x+a+y+b) (x+a+y+b+t) (x+a+y+b+z+t)
  unfold correlation
  omega

theorem correlation_ge_five (a b x y z t : Int) :
    overlap (x+a+y) (x+a+y+b) (x+a+t) (x+a+y+t) ≤ correlation a b x y z t := by
  have h1 := overlap_nonneg x (x+a) t (x+t)
  have h2 := overlap_nonneg x (x+a) (x+a+t) (x+a+y+t)
  have h3 := overlap_nonneg x (x+a) (x+a+y+b+t) (x+a+y+b+z+t)
  have h4 := overlap_nonneg (x+a+y) (x+a+y+b) t (x+t)
  have h6 := overlap_nonneg (x+a+y) (x+a+y+b) (x+a+y+b+t) (x+a+y+b+z+t)
  unfold correlation
  omega

theorem correlation_ge_six (a b x y z t : Int) :
    overlap (x+a+y) (x+a+y+b) (x+a+y+b+t) (x+a+y+b+z+t) ≤ correlation a b x y z t := by
  have h1 := overlap_nonneg x (x+a) t (x+t)
  have h2 := overlap_nonneg x (x+a) (x+a+t) (x+a+y+t)
  have h3 := overlap_nonneg x (x+a) (x+a+y+b+t) (x+a+y+b+z+t)
  have h4 := overlap_nonneg (x+a+y) (x+a+y+b) t (x+t)
  have h5 := overlap_nonneg (x+a+y) (x+a+y+b) (x+a+t) (x+a+y+t)
  unfold correlation
  omega

theorem correlation_ge_four_five (a b x y z t : Int) :
    overlap (x+a+y) (x+a+y+b) t (x+t) +
    overlap (x+a+y) (x+a+y+b) (x+a+t) (x+a+y+t) ≤ correlation a b x y z t := by
  have h1 := overlap_nonneg x (x+a) t (x+t)
  have h2 := overlap_nonneg x (x+a) (x+a+t) (x+a+y+t)
  have h3 := overlap_nonneg x (x+a) (x+a+y+b+t) (x+a+y+b+z+t)
  have h6 := overlap_nonneg (x+a+y) (x+a+y+b) (x+a+y+b+t) (x+a+y+b+z+t)
  unfold correlation
  omega

theorem witness_bx (a b x y z : Int) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    min b x ≤ correlation a b x y z (x+a+y) := by
  have h := correlation_ge_four a b x y z (x+a+y)
  have he : overlap (x+a+y) (x+a+y+b) (x+a+y) (x+(x+a+y)) = min b x := by
    unfold overlap
    omega
  omega

theorem witness_by (a b x y z : Int) (hb : 0 ≤ b) (hy : 0 ≤ y) :
    min b y ≤ correlation a b x y z y := by
  have h := correlation_ge_five a b x y z y
  have he : overlap (x+a+y) (x+a+y+b) (x+a+y) (x+a+y+y) = min b y := by
    unfold overlap
    omega
  omega

theorem witness_bz (a b x y z : Int) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    min b z ≤ correlation a b x y z (-b) := by
  have h := correlation_ge_six a b x y z (-b)
  have he : overlap (x+a+y) (x+a+y+b) (x+a+y+b+(-b)) (x+a+y+b+z+(-b)) = min b z := by
    unfold overlap
    omega
  omega

theorem witness_combined (a b x y z : Int) (ha : 0 ≤ a) (hb : a ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min (x+y) (b-a) ≤ correlation a b x y z (x+a+y) := by
  have h := correlation_ge_four_five a b x y z (x+a+y)
  have he : min (x+y) (b-a) ≤
      overlap (x+a+y) (x+a+y+b) (x+a+y) (x+(x+a+y)) +
      overlap (x+a+y) (x+a+y+b) (x+a+(x+a+y)) (x+a+y+(x+a+y)) := by
    unfold overlap
    omega
  omega

theorem witness_a (a b x y z : Int) (ha : 0 ≤ a) (hb : a ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (_hz : 0 ≤ z) :
    correlation a b x y z a = min a y + min a x := by
  have z2 : overlap x (x+a) (x+a+a) (x+a+y+a) = 0 := overlap_zero1 (by omega)
  have z3 : overlap x (x+a) (x+a+y+b+a) (x+a+y+b+z+a) = 0 := overlap_zero1 (by omega)
  have z4 : overlap (x+a+y) (x+a+y+b) a (x+a) = 0 := overlap_zero2 (by omega)
  have z6 : overlap (x+a+y) (x+a+y+b) (x+a+y+b+a) (x+a+y+b+z+a) = 0 := overlap_zero1 (by omega)
  have h1 : overlap x (x+a) a (x+a) = min a x := by unfold overlap; omega
  have h5 : overlap (x+a+y) (x+a+y+b) (x+a+a) (x+a+y+a) = min a y := by unfold overlap; omega
  unfold correlation
  rw [z2,z3,z4,z6,h1,h5]
  omega

theorem witness_neg_a (a b x y z : Int) (ha : 0 ≤ a) (hb : a ≤ b)
    (_hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    correlation a b x y z (-a) = min a y + min a z := by
  have z1 : overlap x (x+a) (-a) (x+(-a)) = 0 := overlap_zero2 (by omega)
  have z3 : overlap x (x+a) (x+a+y+b+(-a)) (x+a+y+b+z+(-a)) = 0 := overlap_zero1 (by omega)
  have z4 : overlap (x+a+y) (x+a+y+b) (-a) (x+(-a)) = 0 := overlap_zero2 (by omega)
  have z5 : overlap (x+a+y) (x+a+y+b) (x+a+(-a)) (x+a+y+(-a)) = 0 := overlap_zero2 (by omega)
  have h2 : overlap x (x+a) (x+a+(-a)) (x+a+y+(-a)) = min a y := by unfold overlap; omega
  have h6 : overlap (x+a+y) (x+a+y+b) (x+a+y+b+(-a)) (x+a+y+b+z+(-a)) = min a z := by unfold overlap; omega
  unfold correlation
  rw [z1,z3,z4,z5,h2,h6]
  omega

theorem correlation_lower (a b x y z m : Int)
    (ha : 0 ≤ a) (hb : a ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hbal : a+b = x+y+z)
    (hpeak : ∀ t : Int, correlation a b x y z t ≤ m) :
    3*(a+b) ≤ 7*m := by
  have hb0 : 0 ≤ b := by omega
  have h1 := witness_bx a b x y z hb0 hx
  have h2 := witness_by a b x y z hb0 hy
  have h3 := witness_bz a b x y z hb0 hz
  have h4 := witness_combined a b x y z ha hb hx hy
  have h5 := witness_a a b x y z ha hb hx hy hz
  have h6 := witness_neg_a a b x y z ha hb hx hy hz
  apply six_witness_lower a b x y z m ha hb hx hy hz hbal
  · have := hpeak (x+a+y); omega
  · have := hpeak y; omega
  · have := hpeak (-b); omega
  · have := hpeak (x+a+y); omega
  · have := hpeak a; omega
  · have := hpeak (-a); omega

theorem overlap_reflection (L l r s e : Int) :
    overlap l r s e = overlap (L-r) (L-l) (L-e) (L-s) := by
  unfold overlap
  omega

theorem overlap_reflection_congr (L : Int) {l r s e l' r' s' e' : Int}
    (hl : l' = L-r) (hr : r' = L-l) (hs : s' = L-e) (he : e' = L-s) :
    overlap l r s e = overlap l' r' s' e' := by
  rw [hl,hr,hs,he]
  exact overlap_reflection L l r s e

theorem correlation_reflection (a b x y z t : Int) :
    correlation a b x y z t = correlation b a z y x (-t) := by
  have h1 : overlap x (x+a) t (x+t) =
      overlap (z+b+y) (z+b+y+a) (z+b+y+a+(-t)) (z+b+y+a+x+(-t)) := by
    apply overlap_reflection_congr (x+a+y+b+z) <;> omega
  have h2 : overlap x (x+a) (x+a+t) (x+a+y+t) =
      overlap (z+b+y) (z+b+y+a) (z+b+(-t)) (z+b+y+(-t)) := by
    apply overlap_reflection_congr (x+a+y+b+z) <;> omega
  have h3 : overlap x (x+a) (x+a+y+b+t) (x+a+y+b+z+t) =
      overlap (z+b+y) (z+b+y+a) (-t) (z+(-t)) := by
    apply overlap_reflection_congr (x+a+y+b+z) <;> omega
  have h4 : overlap (x+a+y) (x+a+y+b) t (x+t) =
      overlap z (z+b) (z+b+y+a+(-t)) (z+b+y+a+x+(-t)) := by
    apply overlap_reflection_congr (x+a+y+b+z) <;> omega
  have h5 : overlap (x+a+y) (x+a+y+b) (x+a+t) (x+a+y+t) =
      overlap z (z+b) (z+b+(-t)) (z+b+y+(-t)) := by
    apply overlap_reflection_congr (x+a+y+b+z) <;> omega
  have h6 : overlap (x+a+y) (x+a+y+b) (x+a+y+b+t) (x+a+y+b+z+t) =
      overlap z (z+b) (-t) (z+(-t)) := by
    apply overlap_reflection_congr (x+a+y+b+z) <;> omega
  unfold correlation
  rw [h1,h2,h3,h4,h5,h6]
  omega

/-- Universal lower bound without orienting the two A intervals. -/
theorem all_correlation_lower (a b x y z m : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hbal : a+b = x+y+z)
    (hpeak : ∀ t : Int, correlation a b x y z t ≤ m) :
    3*(a+b) ≤ 7*m := by
  by_cases hab : a ≤ b
  · exact correlation_lower a b x y z m ha hab hx hy hz hbal hpeak
  · have hr : ∀ t : Int, correlation b a z y x t ≤ m := by
      intro t
      rw [correlation_reflection]
      exact hpeak (-t)
    have h := correlation_lower b a z y x m hb (by omega) hz hy hx (by omega) hr
    omega

#print axioms witness_bx
#print axioms witness_by
#print axioms witness_bz
#print axioms witness_combined
#print axioms witness_a
#print axioms witness_neg_a
#print axioms correlation_reflection
#print axioms all_correlation_lower

end Erdos36.TwoIntervals

/-
Three multiple-hit rows cannot occupy a saturated two-by-two middle grid.

This file proves the finite additive obstruction.  The abstract predicates L
and R must be connected to the actual outer neighbor sets before using the
result in a Hall argument.  No matching theorem is claimed here.

The main theorem is invariant under exchanging either pair of middle marks.
Label the full row by v0 and the full column by w0.  The three occupied
corners are then (v0,w0), (v0,w1), (v1,w0), covering all four choices of the
missing corner without a numerical search or a solver premise.
-/
import Lean

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650MultiCorner

/-- The saturated crossing rectangle forbids this internal gap in an outer
set.  Both argument orders are quantified, so reversing a middle order
does not change the geometric condition. -/
def AvoidsGap (S : Int → Prop) (d : Int) : Prop :=
  ∀ x y : Int, S x → S y → y - x ≠ d

theorem avoidsGap_neg {S : Int → Prop} {d : Int}
    (h : AvoidsGap S d) : AvoidsGap S (-d) := by
  intro x y hx hy he
  have hn := h y x hy hx
  omega

/-- Injective stride labels on a saturated crossing rectangle forbid
the difference of its two middle marks inside the outer set. -/
theorem crossing_injective_avoids_gap
    (S : Int → Prop) (b0 b1 : Int) (hne : b0 ≠ b1)
    (hinj : ∀ p q : Int × Int, S p.1 → S q.1 →
      (p.2 = b0 ∨ p.2 = b1) → (q.2 = b0 ∨ q.2 = b1) →
      p.2 - p.1 = q.2 - q.1 → p = q) : AvoidsGap S (b1 - b0) := by
  intro x y hx hy hdiff
  have heq := hinj (x, b0) (y, b1) hx hy (Or.inl rfl) (Or.inr rfl)
    (by dsimp; omega)
  exact hne (congrArg Prod.snd heq)

/-- A full two-point row reflected into an outer set either meets the
exceptional row or creates its forbidden gap. -/
theorem reflected_pair_forces_overlap
    (S T : Int → Prop) (v w0 w1 c p : Int)
    (h0 : S (2 * v - w0)) (h1 : S (2 * v - w1))
    (hgap : AvoidsGap T (w1 - w0))
    (hcomplete : ∀ x : Int, S x → x = c ∨ T (2 * p - x)) :
    c = 2 * v - w0 ∨ c = 2 * v - w1 := by
  have hc0 := hcomplete (2 * v - w0) h0
  have hc1 := hcomplete (2 * v - w1) h1
  rcases hc0 with hc0 | hc0
  · exact Or.inl hc0.symm
  rcases hc1 with hc1 | hc1
  · exact Or.inr hc1.symm
  have hn := hgap (2 * p - (2 * v - w0))
    (2 * p - (2 * v - w1)) hc0 hc1
  omega

/-- Three occupied cells of a two-by-two middle grid are incompatible
with saturation on both sides.  No order assumptions are needed: either
orientation of each pair of distinct middle marks is covered.

The exceptional left row is the third corner (v1,w0); the exceptional
right row is (v0,w1).  Every other saturated pair must be a single middle
hit and therefore reflect into the opposite outer set.
-/
theorem three_corners
    (L R : Int → Prop) (v0 v1 w0 w1 : Int)
    (hv : v0 ≠ v1) (hw : w0 ≠ w1)
    (hl0 : L (2 * v0 - w0)) (hl1 : L (2 * v0 - w1))
    (hr0 : R (2 * w0 - v0)) (hr1 : R (2 * w0 - v1))
    (hgapL : AvoidsGap L (v1 - v0))
    (hgapR : AvoidsGap R (w1 - w0))
    (hcompleteL : ∀ x : Int, L x →
      x = 2 * v1 - w0 ∨ R (2 * v1 - x))
    (hcompleteR : ∀ z : Int, R z →
      z = 2 * w1 - v0 ∨ L (2 * w1 - z)) : False := by
  have hleft := reflected_pair_forces_overlap L R v0 w0 w1
    (2 * v1 - w0) v1 hl0 hl1 hgapR hcompleteL
  have hright := reflected_pair_forces_overlap R L w0 v0 v1
    (2 * w1 - v0) w1 hr0 hr1 hgapL hcompleteR
  rcases hleft with hleft | hleft <;>
    rcases hright with hright | hright <;> omega

/-- Among three consecutive progression marks drawn from four ordered
middle coordinates, one of the two half gaps is the progression step. -/
theorem three_points_force_half_gap
    (v0 v1 w0 w1 x a : Int)
    (h01 : v0 < v1) (h12 : v1 < w0) (h23 : w0 < w1)
    (ha : 0 < a)
    (hx : x = v0 ∨ x = v1 ∨ x = w0 ∨ x = w1)
    (hx1 : x + a = v0 ∨ x + a = v1 ∨ x + a = w0 ∨ x + a = w1)
    (hx2 : x + 2 * a = v0 ∨ x + 2 * a = v1 ∨
      x + 2 * a = w0 ∨ x + 2 * a = w1) :
    a = v1 - v0 ∨ a = w1 - w0 := by
  rcases hx with hx | hx | hx | hx <;>
    rcases hx1 with hx1 | hx1 | hx1 | hx1 <;>
    rcases hx2 with hx2 | hx2 | hx2 | hx2 <;> omega

/-- Three middle hits force a predecessor in the left block and a
successor in the right block, at the same endpoint and stride. -/
theorem three_middle_outer_bounds
    (k N a u v z : Int)
    (hv : v = u + a) (hvlo : k + N < v)
    (hvhi : v + 2 * a ≤ k + 2 * N)
    (hzhi : z ≤ k + 2 * N + a) :
    2 * a < N ∧ k < u - a ∧ z + a < k + 3 * N := by
  omega

/-- Once the actual progression's outer predecessor and successor have
been placed in L and R, saturation excludes three middle hits. -/
theorem three_middle_impossible
    (L R : Int → Prop) (v0 v1 w0 w1 x a u z : Int)
    (h01 : v0 < v1) (h12 : v1 < w0) (h23 : w0 < w1)
    (ha : 0 < a)
    (hx : x = v0 ∨ x = v1 ∨ x = w0 ∨ x = w1)
    (hx1 : x + a = v0 ∨ x + a = v1 ∨ x + a = w0 ∨ x + a = w1)
    (hx2 : x + 2 * a = v0 ∨ x + 2 * a = v1 ∨
      x + 2 * a = w0 ∨ x + 2 * a = w1)
    (hu0 : L (u - a)) (hu1 : L u)
    (hz0 : R z) (hz1 : R (z + a))
    (hgapL : AvoidsGap L (v1 - v0))
    (hgapR : AvoidsGap R (w1 - w0)) : False := by
  have hh := three_points_force_half_gap v0 v1 w0 w1 x a
    h01 h12 h23 ha hx hx1 hx2
  rcases hh with hh | hh
  · have hn := hgapL (u - a) u hu0 hu1
    omega
  · have hn := hgapR z (z + a) hz0 hz1
    omega

#print axioms avoidsGap_neg
#print axioms crossing_injective_avoids_gap
#print axioms reflected_pair_forces_overlap
#print axioms three_corners
#print axioms three_points_force_half_gap
#print axioms three_middle_outer_bounds
#print axioms three_middle_impossible

end Erdos650MultiCorner

import Lean.Elab.Tactic.Omega

/-! Arithmetic bridge for characteristic-two commuting matrix counts.
The matrix enumeration, polynomial identities and analytic estimates are
separately justified in the research note, not formalized by these lemmas. -/
namespace CharTwoTailArithmetic

theorem loss_floor (L r2 defect sq extra : Int)
    (hdef : defect ≤ r2) (hsq : 0 ≤ sq) (hextra : 0 ≤ extra)
    (h : 2*L = 2*r2-defect+sq+extra) : r2 ≤ 2*L := by
  omega

theorem sixteen_loss (L D d2 boundary sq extra : Int)
    (hb : 0 ≤ boundary) (hs : 0 ≤ sq) (he : 0 ≤ extra)
    (h : 16*L-(4*D-d2) = boundary+8*sq+8*extra) :
    4*D-d2 ≤ 16*L := by
  omega

theorem dimension_loss (L r2 d2 : Int)
    (hr : d2 ≤ 16*r2) (hl : r2 ≤ 2*L) : d2 ≤ 32*L := by
  omega

theorem nineteen_margin (L D d2 : Int)
    (h : 4*D-d2 ≤ 16*L) :
    4*D-d2+1-19*L ≤ 1-3*L := by
  omega

theorem small_dimension_margin (L : Int) (h : 1 ≤ L) :
    1-3*L ≤ -2 := by
  omega

theorem uniform_margin (L D d2 : Int)
    (h : 4*D-d2 ≤ 16*L) (hl : d2 ≤ 32*L) :
    32*(4*D-d2+1-19*L) ≤ 32-3*d2 := by
  omega

/-- Twice the exponent for the higher-rank subfield case. -/
theorem field_margin (d2 : Int) (h : 9 ≤ d2) :
    2*(2*(d2-1))+5*(2-d2) ≤ -3 := by
  omega

/-- Twice the exponent for the graph-field centralizer estimate. -/
theorem graph_field_margin (d d2 : Int) (hd : 3 ≤ d)
    (hd2 : 3*d ≤ d2) :
    -3*d2+7*d+3 ≤ -3 := by
  omega

theorem graph_field_uniform_margin (d d2 : Int)
    (hd2 : 3*d ≤ d2) :
    3*(-3*d2+7*d+3) ≤ 9-2*d2 := by
  omega

/-- Pure graph large-rank loss; loss36 represents 36 times L. -/
theorem pure_graph_loss (d d2 loss36 : Int)
    (h : loss36 = 9*d2-36*d-36)
    (hb : 0 ≤ 7*d2-36*d-36) : 2*d2 ≤ loss36 := by
  omega

theorem pure_graph_large_margin (d2 loss36 : Int)
    (h : 2*d2 ≤ loss36) :
    36*(2*d2-2)-50*loss36 ≤ -72-28*d2 := by
  omega

theorem pure_graph_small_margin (d2 : Int)
    (h : d2 ≤ 25) : 2*(d2-1)-50 ≤ -2 := by
  omega

end CharTwoTailArithmetic

#print axioms CharTwoTailArithmetic.loss_floor
#print axioms CharTwoTailArithmetic.sixteen_loss
#print axioms CharTwoTailArithmetic.dimension_loss
#print axioms CharTwoTailArithmetic.nineteen_margin
#print axioms CharTwoTailArithmetic.small_dimension_margin
#print axioms CharTwoTailArithmetic.uniform_margin
#print axioms CharTwoTailArithmetic.field_margin

#print axioms CharTwoTailArithmetic.graph_field_margin
#print axioms CharTwoTailArithmetic.graph_field_uniform_margin

#print axioms CharTwoTailArithmetic.pure_graph_loss
#print axioms CharTwoTailArithmetic.pure_graph_large_margin
#print axioms CharTwoTailArithmetic.pure_graph_small_margin

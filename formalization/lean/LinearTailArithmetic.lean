import Lean.Elab.Tactic.Omega

/-! Exact arithmetic identities underlying the linear-simple-group tail.
Group-theoretic counts, probability, and asymptotics are not formalized here. -/
namespace LinearTailArithmetic

private theorem pullFour (x y : Int) : x * (4 * y) = 4 * (x * y) := by
  rw [← Int.mul_assoc, Int.mul_comm x 4, Int.mul_assoc]

/-- The commuting-class exponent loss is controlled by a perfect square. -/
theorem commuting_square_identity (d r a : Int) :
    4 * (2*r*(d-r) - 2*a*(r-a) - 2*(r-a)*(d-r-(r-a))) -
      (4*(2*r*(d-r)) - d*d) = (d-4*r+4*a)*(d-4*r+4*a) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    pullFour, show d*r = r*d from Int.mul_comm d r,
    show a*r = r*a from Int.mul_comm a r,
    show d*a = a*d from Int.mul_comm d a]
  omega

/-- The identity yields a strictly negative tail margin once the loss grows. -/
theorem five_chord_margin (D d2 L sq : Int)
    (hs : 0 ≤ sq) (h : 4*L - (4*D-d2) = sq) :
    4*D-d2+1-5*L ≤ 1-L := by
  omega

/-- The dimension lower bound follows from the class and loss bounds. -/
theorem loss_floor (D d2 L : Int)
    (hD : 8*D ≥ 3*d2) (hL : 4*L ≥ 4*D-d2) : 8*L ≥ d2 := by
  omega

/-- Arithmetic bound after the extra product-equation solutions are counted. -/
theorem trace_fiber_arithmetic (s N base extra : Int)
    (he : extra ≤ 2*s)
    (hN : N = base + extra) : N ≤ base + 2*s := by
  omega

/-- The paired-kernel exponent, after doubling to avoid fractions. -/
theorem paired_exponent (d2 exponent : Int)
    (hd : 9 ≤ d2) (he : 2*exponent = 6-d2) : 2*exponent ≤ -3 := by
  omega

/-- Rank-one case in dimension four: one order constraint resolves the boundary. -/
theorem rank_one_exception : (4*6-16+1-1 : Int) - 5*2 = -2 := by
  decide

end LinearTailArithmetic

#print axioms LinearTailArithmetic.commuting_square_identity
#print axioms LinearTailArithmetic.five_chord_margin
#print axioms LinearTailArithmetic.loss_floor
#print axioms LinearTailArithmetic.trace_fiber_arithmetic
#print axioms LinearTailArithmetic.paired_exponent
#print axioms LinearTailArithmetic.rank_one_exception

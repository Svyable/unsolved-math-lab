import Lean.Elab.Tactic.Omega

/-! Arithmetic consequences of the proposed alternating-quotient obstruction.
The combinatorial interpretations, asymptotic estimates and probability theorem
are not formalized here. No additional axioms or admitted proofs. -/
namespace SquareWeightArithmetic

/-- Each fixed point of the inversion involution is moved by at least one
of the three prime-order generators; their fixed-point budgets are d,d/2,d/3. -/
theorem fixed_point_budget (d f x y z : Nat)
    (cover : f ≤ x + y + z) (hx : x ≤ d)
    (hy : 2 * y ≤ d) (hz : 3 * z ≤ d) : 6 * f ≤ 11 * d := by
  omega

/-- For a permutation of m points with d transpositions and f fixed points,
this budget forces the moved support to exceed one half by a linear margin. -/
theorem support_gap (m d f : Nat) (hm : m = 2 * d + f)
    (hf : 6 * f ≤ 11 * d) : 6 * m ≤ 23 * d := by
  omega

/-- In the centralizer of t, a counts swaps of pairs of t-orbits, b counts
flips of individual t-orbits, c counts transpositions on t-fixed points.
The loss of the leading factorial exponent is a+b. -/
theorem generic_commuting_loss (m d f a b c : Nat)
    (hm : m = 2 * d + f) (hd : d = 2 * a + b + c)
    (hc : 2 * c ≤ f) : 4 * d ≤ 4 * (a + b) + m := by
  omega

/-- With prime orders 3,5,7 the factorial loss is at least m/92. -/
theorem mixed_prime_loss (m d f a b c : Nat)
    (hm : m = 2 * d + f) (hd : d = 2 * a + b + c)
    (hc : 2 * c ≤ f) (hf : 6 * f ≤ 11 * d) : m ≤ 92 * (a + b) := by
  omega

/-- Refined invariant-kernel count exponent is 2*d-f, while the
survival probability loses a+b. Five chords give a uniform strict margin. -/
theorem five_chord_margin (m d f a b c : Nat)
    (hm : m = 2 * d + f) (hd : d = 2 * a + b + c)
    (hc : 2 * c ≤ f) (hf : 6 * f ≤ 11 * d) :
    m + 92 * (2 * d) ≤ 92 * (5 * (a + b) + f) := by
  omega

/-- 139/105 = 2 - 1/3 - 1/5 - 1/7 is the kernel-count exponent. -/
theorem kernel_exponent_numerator : 2 * 105 = 139 + 35 + 21 + 15 := by
  decide

/-- 122/92 > 139/105; the strict margin gives summability. -/
theorem fixed_kernel_margin : 139 * 92 < 122 * 105 := by
  decide

/-- Three chords already suffice for the paired-kernel tail estimate. -/
theorem paired_kernel_margin : 2 * 139 < 3 * 105 := by
  decide

end SquareWeightArithmetic

#print axioms SquareWeightArithmetic.fixed_point_budget
#print axioms SquareWeightArithmetic.support_gap
#print axioms SquareWeightArithmetic.generic_commuting_loss
#print axioms SquareWeightArithmetic.mixed_prime_loss
#print axioms SquareWeightArithmetic.five_chord_margin
#print axioms SquareWeightArithmetic.kernel_exponent_numerator
#print axioms SquareWeightArithmetic.fixed_kernel_margin
#print axioms SquareWeightArithmetic.paired_kernel_margin

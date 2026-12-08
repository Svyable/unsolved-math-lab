import Lean.Elab.Tactic.Omega

/-! Arithmetic bridge for the alternating tail without distinct-prime
assumptions. This does not formalize Stirling's formula, permutation counts,
character bounds, or the full probabilistic theorem. -/
namespace TripleAlternatingTail

/-- d transpositions of t; f fixed points. a swaps of t-pairs,
b individual flips, c transpositions among the fixed points, w unused
fixed points. Four conjugates generate the almost simple group. -/
theorem factorial_loss (d f a b c w : Int)
    (hd : d = 2*a+b+c) (hf : f = 2*c+w) :
    2*d-f-5*(a+b) = -(a+3*b+w) := by
  omega

theorem total_degree (m d f a b c w : Int)
    (hm : m = 2*d+f) (hd : d = 2*a+b+c) (hf : f = 2*c+w) :
    m = 4*a+2*b+4*c+w := by
  omega

theorem zero_loss_boundary (m d f a b c w : Int)
    (hm : m = 2*d+f) (hd : d = 2*a+b+c) (hf : f = 2*c+w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hl : a+3*b+w = 0) :
    a = 0 ∧ b = 0 ∧ w = 0 ∧ 4*c = m ∧ 4*d = m ∧ 2*f = m := by
  omega

/-- The factorial degree of the exact combined ratio is the same loss. -/
theorem ratio_factorial_degree (m d f a b c w : Int)
    (hm : m = 2*d+f) (hd : d = 2*a+b+c) (hf : f = 2*c+w) :
    6*(d+f)-2*m-5*(a+b+2*c+w) = -(a+3*b+w) := by
  omega

/-- At the zero-loss boundary, the coefficient of log 2 in the
Stirling rate is -2m, before division by m. -/
theorem boundary_entropy (m d f c : Int)
    (hd : 4*d = m) (hf : 2*f = m) (hc : 4*c = m) :
    d-5*c-12*d-6*f+20*c = -2*m := by
  omega

theorem paired_five_margin (m : Int) :
    2*(2*m)-5*m = -m := by
  omega

/-- General centralizer-budget exponent with rational exponents cleared.
If 3*a+b <= 2*scale-gap, doubling the probability exponent gives
at most -gap. -/
theorem centralizer_budget (a b scale gap : Int)
    (h : 3*a+b ≤ 2*scale-gap) :
    3*a+b-2*scale ≤ -gap := by
  omega

/-- For n generators, the class-count exponent is (n-1)*d-f.
This lemma isolates the strict-gap generalization once n*d terms
are represented by nd. -/
theorem general_factorial_margin (nd d f a b loss : Int)
    (h : nd-d-f ≤ loss) (hk : loss < 5*(a+b)) :
    nd-d-f-5*(a+b) < 0 := by
  omega

end TripleAlternatingTail

#print axioms TripleAlternatingTail.factorial_loss
#print axioms TripleAlternatingTail.total_degree
#print axioms TripleAlternatingTail.zero_loss_boundary
#print axioms TripleAlternatingTail.ratio_factorial_degree
#print axioms TripleAlternatingTail.boundary_entropy
#print axioms TripleAlternatingTail.paired_five_margin
#print axioms TripleAlternatingTail.centralizer_budget
#print axioms TripleAlternatingTail.general_factorial_margin

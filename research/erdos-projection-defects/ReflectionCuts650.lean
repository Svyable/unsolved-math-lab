prelude
import Lean.Elab.Tactic.Omega

set_option warningAsError true

namespace Erdos650ReflectionCuts

/-- Four distinct reflected left marks cannot include the second middle mark
when the left span is smaller than the gap from that mark to the right block. -/
theorem lower_reflection_omits_second
    (l0 l1 l2 l3 a b c d r0 r1 r2 r3 : Nat)
    (hl : l0 < l1 ∧ l1 < l2 ∧ l2 < l3)
    (hm : b < c ∧ c < d ∧ d < r0)
    (hr : r0 < r1 ∧ r1 < r2 ∧ r2 < r3)
    (hspan : l3+b < l0+r0)
    (h0 : 2*a = l0+b ∨ 2*a = l0+c ∨ 2*a = l0+d ∨
      2*a = l0+r0 ∨ 2*a = l0+r1 ∨ 2*a = l0+r2 ∨ 2*a = l0+r3)
    (h1 : 2*a = l1+b ∨ 2*a = l1+c ∨ 2*a = l1+d ∨
      2*a = l1+r0 ∨ 2*a = l1+r1 ∨ 2*a = l1+r2 ∨ 2*a = l1+r3)
    (h2 : 2*a = l2+b ∨ 2*a = l2+c ∨ 2*a = l2+d ∨
      2*a = l2+r0 ∨ 2*a = l2+r1 ∨ 2*a = l2+r2 ∨ 2*a = l2+r3)
    (h3 : 2*a = l3+b ∨ 2*a = l3+c ∨ 2*a = l3+d ∨
      2*a = l3+r0 ∨ 2*a = l3+r1 ∨ 2*a = l3+r2 ∨ 2*a = l3+r3) :
    2*a ≠ l0+b ∧ 2*a ≠ l1+b ∧ 2*a ≠ l2+b ∧ 2*a ≠ l3+b := by
  have hmin : l3+b ≤ 2*a := by
    clear h0 h1 h2
    omega
  have hlast : 2*a ≠ l3+b := by
    intro he
    have p0 : 2*a = l0+c ∨ 2*a = l0+d := by
      clear h1 h2 h3
      omega
    have p1 : 2*a = l1+c ∨ 2*a = l1+d := by
      clear h0 h2 h3
      omega
    have p2 : 2*a = l2+c ∨ 2*a = l2+d := by
      clear h0 h1 h3
      omega
    clear h0 h1 h2 h3
    omega
  clear h0 h1 h2 h3
  omega

/-- The reflected right block cannot contain the first upper-middle mark. -/
theorem upper_reflection_omits_first
    (l0 l1 l2 l3 a b c d r0 r1 r2 r3 : Nat)
    (hl : l0 < l1 ∧ l1 < l2 ∧ l2 < l3)
    (hm : l3 < a ∧ a < b ∧ b < c)
    (hr : r0 < r1 ∧ r1 < r2 ∧ r2 < r3)
    (hspan : l3+r3 < c+r0)
    (h0 : 2*d = r0+l0 ∨ 2*d = r0+l1 ∨ 2*d = r0+l2 ∨
      2*d = r0+l3 ∨ 2*d = r0+a ∨ 2*d = r0+b ∨ 2*d = r0+c)
    (h1 : 2*d = r1+l0 ∨ 2*d = r1+l1 ∨ 2*d = r1+l2 ∨
      2*d = r1+l3 ∨ 2*d = r1+a ∨ 2*d = r1+b ∨ 2*d = r1+c)
    (h2 : 2*d = r2+l0 ∨ 2*d = r2+l1 ∨ 2*d = r2+l2 ∨
      2*d = r2+l3 ∨ 2*d = r2+a ∨ 2*d = r2+b ∨ 2*d = r2+c)
    (h3 : 2*d = r3+l0 ∨ 2*d = r3+l1 ∨ 2*d = r3+l2 ∨
      2*d = r3+l3 ∨ 2*d = r3+a ∨ 2*d = r3+b ∨ 2*d = r3+c) :
    2*d ≠ r0+c ∧ 2*d ≠ r1+c ∧ 2*d ≠ r2+c ∧ 2*d ≠ r3+c := by
  have hmax : 2*d ≤ r0+c := by
    clear h1 h2 h3
    omega
  have hfirst : 2*d ≠ r0+c := by
    intro he
    have p1 : 2*d = r1+a ∨ 2*d = r1+b := by
      clear h0 h2 h3
      omega
    have p2 : 2*d = r2+a ∨ 2*d = r2+b := by
      clear h0 h1 h3
      omega
    have p3 : 2*d = r3+a ∨ 2*d = r3+b := by
      clear h0 h1 h2
      omega
    clear h0 h1 h2 h3
    omega
  clear h0 h1 h2 h3
  omega

/-- The span hypotheses come from the same strict outside gap and bounded strides. -/
theorem spans_of_bounded_strides
    (N l0 l3 b c r0 r3 : Nat)
    (hleft : b ≤ l0+N) (hright : r3 ≤ c+N) (hgap : l3+N < r0) :
    l3+b < l0+r0 ∧ l3+r3 < c+r0 := by
  omega

#print axioms lower_reflection_omits_second
#print axioms upper_reflection_omits_first
#print axioms spans_of_bounded_strides

end Erdos650ReflectionCuts


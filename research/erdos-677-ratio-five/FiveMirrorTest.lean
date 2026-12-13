import FiveResidual
namespace Seven.Gap.Mirror
theorem edge :
    let n : Nat := 104956
    let m : Nat := 179824
    n+7 ≤ m ∧ m+4 ≤ 2*(n+4) ∧ D (m%60) 7 = 5*D (n%60) 7 ∧
    denominator n m = 3*7*11*13 ∧ denominator m n = 5*41*43 ∧
    Row.balanced n m = true ∧ Row.balanced m n = false ∧
    denominator m n ∣ M n 7 ∧ denominator m n ∣ (m+2)^2*cell m n 6 4 ∧
    M m 7 ≠ M n 7 := by decide +kernel
#print axioms edge

/-- The previous two-way grid witness is eliminated even though no
single cell can complete either squared row in either orientation. -/
theorem rejectsGrid :
    let n := 62826
    let m := 80338
    Row.balanced n m = true ∧ Row.balanced m n = true ∧
    rest (denominator n m) (n+2) = 119 ∧ rest (denominator m n) (m+2) = 913 ∧
    passes (denominator n m) n n = false ∧ passes (denominator m n) m n = false := by
  decide +kernel

/-- The new size test alone is insufficient, even with the correction ratio. -/
theorem acceptsNoncollision :
    let n := 600065
    let m := 755183
    n+7 ≤ m ∧ D (m%60) 7 = 5*D (n%60) 7 ∧
    denominator n m = 13*31*1489*600071 ∧ denominator m n = 5*29*73*2069*26041 ∧
    passes (denominator n m) n n = true ∧ passes (denominator m n) m n = true ∧
    M m 7 ≠ M n 7 := by
  decide +kernel

#print axioms rejectsGrid
#print axioms acceptsNoncollision
end Seven.Gap.Mirror

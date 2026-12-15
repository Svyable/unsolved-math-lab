import Lean.Elab.Tactic.Omega

/-! Local permutation identities and arithmetic for the prime threshold.
The group generation, Stirling estimates and probability theorem are not
formalized here. Points are 0,...,p, and products act on the right. -/
namespace PrimeThreshold

def a (p x : Nat) : Nat :=
  if x < p-1 then x+1 else if x = p-1 then 0 else x

def binv (p x : Nat) : Nat :=
  if x = 0 then p else if x = p then p-2 else if x = p-1 then x else x-1

def ordinary (p x : Nat) : Nat := binv p (a p x)
def special (p x : Nat) : Nat := binv p (ordinary p x)

theorem ordinary_fixed (p x : Nat) (hp : 5 ≤ p) (hx : x < p-2) :
    ordinary p x = x := by
  have h1 : x < p-1 := by omega
  have h2 : x+1 ≠ p := by omega
  have h3 : x+1 ≠ p-1 := by omega
  simp [ordinary, a, binv, h1, h2, h3]

theorem ordinary_first (p : Nat) (hp : 5 ≤ p) :
    ordinary p (p-2) = p-1 := by
  have h1 : p-2 < p-1 := by omega
  have h2 : p-2+1 = p-1 := by omega
  have h3 : p-1 ≠ 0 := by omega
  have h4 : p-1 ≠ p := by omega
  simp [ordinary, a, binv, h1, h2, h3, h4]

theorem ordinary_second (p : Nat) (_hp : 5 ≤ p) :
    ordinary p (p-1) = p := by
  simp [ordinary, a, binv]

theorem ordinary_third (p : Nat) (hp : 5 ≤ p) :
    ordinary p p = p-2 := by
  have h1 : ¬ p < p-1 := by omega
  have h2 : p ≠ p-1 := by omega
  have h3 : p ≠ 0 := by omega
  simp [ordinary, a, binv, h1, h2, h3]

/-- The ordinary marker cubed is trivial on every point of the block. -/
theorem ordinary_cube (p x : Nat) (hp : 5 ≤ p) (hx : x ≤ p) :
    ordinary p (ordinary p (ordinary p x)) = x := by
  by_cases h : x < p-2
  · rw [ordinary_fixed p x hp h, ordinary_fixed p x hp h, ordinary_fixed p x hp h]
  · have cases : x = p-2 ∨ x = p-1 ∨ x = p := by omega
    rcases cases with h | h | h
    · subst x
      rw [ordinary_first p hp, ordinary_second p hp, ordinary_third p hp]
    · subst x
      rw [ordinary_second p hp, ordinary_third p hp, ordinary_first p hp]
    · subst x
      rw [ordinary_third p hp, ordinary_first p hp, ordinary_second p hp]

theorem special_first (p : Nat) (hp : 5 ≤ p) :
    special p (p-2) = p-1 := by
  have h1 : p-1 ≠ 0 := by omega
  have h2 : p-1 ≠ p := by omega
  simp [special, ordinary_first p hp, binv, h1, h2]

theorem special_second (p : Nat) (hp : 5 ≤ p) :
    special p (p-1) = p-2 := by
  have h1 : p ≠ 0 := by omega
  simp [special, ordinary_second p hp, binv, h1]

/-- On the exceptional block the same marker has a nontrivial cube. -/
theorem special_cube_moves (p : Nat) (hp : 5 ≤ p) :
    special p (special p (special p (p-2))) ≠ p-2 := by
  rw [special_first p hp, special_second p hp, special_first p hp]
  omega

/-- For equal prime factors p=2r+1, n<p-1 leaves a strict budget gap.
The products rd and nd are supplied as separate integers. -/
theorem budget_gap (rd rf nd d : Int) (h : rf ≤ nd)
    (hn : nd+d ≤ 2*rd) : d ≤ 2*rd-rf := by
  omega

/-- Exact discrete virtual-deficiency excess numerators. -/
theorem triple_excess : (105 : Int)-35-21-15 = 34 := by decide
theorem quadruple_excess : (45 : Int)-10-6-10-6 = 13 := by decide

end PrimeThreshold

#print axioms PrimeThreshold.ordinary_fixed
#print axioms PrimeThreshold.ordinary_first
#print axioms PrimeThreshold.ordinary_second
#print axioms PrimeThreshold.ordinary_third
#print axioms PrimeThreshold.ordinary_cube
#print axioms PrimeThreshold.special_first
#print axioms PrimeThreshold.special_second
#print axioms PrimeThreshold.special_cube_moves
#print axioms PrimeThreshold.budget_gap
#print axioms PrimeThreshold.triple_excess
#print axioms PrimeThreshold.quadruple_excess

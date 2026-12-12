import Lean.Elab.Tactic.Omega

namespace ErdosTriple

theorem divisor_eq_of_lt_twice
    {a b : Nat} (_ha : 0 < a) (hbpos : 0 < b) (hab : a ∣ b)
    (hbound : b < 2 * a) : b = a := by
  obtain ⟨k, hk⟩ := hab
  subst b
  cases k with
  | zero =>
    simp at hbpos
  | succ k =>
    cases k with
    | zero => simp
    | succ t =>
      have htwo : 2 ≤ Nat.succ (Nat.succ t) := by omega
      have hmul : a * 2 ≤ a * Nat.succ (Nat.succ t) :=
        Nat.mul_le_mul_left a htwo
      exact False.elim ((Nat.not_lt_of_ge hmul) (by simpa [Nat.mul_comm] using hbound))

def StrictlySnug (xs : List Nat) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, a < 2*b

def DivAntichain (xs : List Nat) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, a ∣ b → a = b

theorem snug_implies_divisibility_antichain
    (xs : List Nat) (h : StrictlySnug xs) : DivAntichain xs := by
  intro a ha b hb hab
  have hbound := h b hb a ha
  have hap : 0 < a := by omega
  have hbpos : 0 < b := by
    have hs := h a ha b hb
    omega
  exact (divisor_eq_of_lt_twice hap hbpos hab hbound).symm

/-- Sharp endpoint: strict upper bound is necessary. -/
theorem boundary_not_antichain :
    ¬ DivAntichain [1,2] := by
  intro h
  have hc := h 1 (by simp) 2 (by simp) (by decide)
  omega

/- Missing formal bridge for the exact FormalConjectures IsSnug:
   its epsilon/real-cast bound should imply StrictlySnug for epsilon <= 1.
   This standalone core source uses a mathematically equivalent pairwise
   strict inequality, not an assertion that the Mathlib definition has
   already been connected. -/

#print axioms divisor_eq_of_lt_twice
#print axioms snug_implies_divisibility_antichain
#print axioms boundary_not_antichain
end ErdosTriple

namespace Erdos650ScaleThree

/-- The known Hall-pair inequality, specialized to a nine-element
subset, excludes neighborhoods of size at most seven. -/
theorem hall_pair_nine_at_least_eight (g : Nat)
    (h : 6 * 9 ≤ g * (g - 1) + 4) : 8 ≤ g := by
  by_cases hg : 8 ≤ g
  · exact hg
  · have hg7 : g ≤ 7 := by omega
    have hgm : g - 1 ≤ 6 := by omega
    have hprod : g * (g - 1) ≤ 7 * 6 :=
      Nat.mul_le_mul hg7 hgm
    omega

/-
BLOCKED_ERDOS_650_F3_9:
Exact missing lemma:
  Under the original open interval (x, x + 3*N), every nine-element
  A ⊆ {1,...,N} has a full nine-pair divisor matching,
  OR construct an exact counterexample with maximum matching eight.
The Hall-pair inequality proves only minimum matching size >= 8.
The assertion f₃(9) = 9 (or = 8) is NOT present here.
-/

#print axioms hall_pair_nine_at_least_eight
end Erdos650ScaleThree

namespace Erdos1005WXZ

def exceptions : List Nat :=
  [7, 9, 11, 15, 19, 23, 25, 27, 31, 35, 39, 49, 51, 63, 91]

def vanDoornUpper (n : Nat) : Nat :=
  n / 4 + (if n % 4 == 0 then 1 else if n % 4 == 3 then 4 else 2)

def correction (n : Nat) : Nat :=
  if n == 15 || n == 27 then 2
  else if exceptions.contains n then 1 else 0

def expected (n : Nat) : Nat :=
  vanDoornUpper n - correction n

theorem expected_sample :
    expected 4 = 2 ∧ expected 7 = 4 ∧ expected 15 = 5 ∧
    expected 27 = 8 ∧ expected 92 = 24 := by
  decide

/-
BLOCKED_ERDOS_1005_WXZ_ALL_N:
Exact missing theorem:
  ∀ n : Nat, 4 ≤ n → FareyInterveningMinimum n = expected n
where FareyInterveningMinimum computes the minimum number of
intervening Farey fractions whose numerator and denominator differences
have opposite signs, from the actual sorted reduced Farey sequence.
Neither the global analytic inequality for n >= 5504798 nor the
verified finite computation for all 4 <= n < 5504798 has been
formalized in this file. The definition 'expected' is only the
Wang-Xie-Zhao claimed RHS; no circular definition of the LHS.
-/

#print axioms expected_sample
end Erdos1005WXZ

namespace ErdosTriple

/-- The order-theoretic content of the epsilon <= 1 snug condition:
all entries are at least an actual minimum and strictly below twice it. -/
def SnugAtMostOne (xs : List Nat) : Prop :=
  ∃ m : Nat, m ∈ xs ∧ (∀ a ∈ xs, m ≤ a) ∧
    (∀ a ∈ xs, a < 2*m)

theorem snug_at_most_one_antichain (xs : List Nat)
    (h : SnugAtMostOne xs) : DivAntichain xs := by
  obtain ⟨m, hm, hmin, hmax⟩ := h
  apply snug_implies_divisibility_antichain
  intro a ha b hb
  have hupper := hmax a ha
  have hlower := hmin b hb
  have hdouble : 2*m ≤ 2*b := Nat.mul_le_mul_left 2 hlower
  omega

#print axioms snug_at_most_one_antichain
end ErdosTriple

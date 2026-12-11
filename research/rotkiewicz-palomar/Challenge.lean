import Mathlib.NumberTheory.LucasLehmer

/-!
# Rotkiewicz's theorem (1965) — Challenge

Exact statement copied from Formal Conjectures
`FormalConjectures/Wikipedia/Mersenne.lean` (category `research solved`;
upstream proof is a `sorry`). The proof is in `Solution.lean`.

Scope: the classical implication only. This entry does NOT prove that
infinitely many Mersenne numbers are squarefree, nor that infinitely many
primes are non-Wieferich unconditionally.
-/

/-- Copied verbatim from Formal Conjectures
`FormalConjecturesForMathlib/NumberTheory/WieferichPrime.lean` (Apache-2.0). -/
@[mk_iff]
structure IsWieferichPrimeBase (a p : ℕ) : Prop where
  prime : p.Prime
  sq_dvd_pow_sub_one : p ^ 2 ∣ a ^ (p - 1) - 1

/-- Copied verbatim from Formal Conjectures. -/
abbrev IsWieferichPrime (p : ℕ) : Prop := IsWieferichPrimeBase 2 p

namespace Mersenne

/--
Rotkiewicz's theorem (1965): if infinitely many values $M_n = 2^n - 1$ are squarefree, then
infinitely many primes fail `IsWieferichPrime`. Allowing $n$ to range over all natural numbers
rather than only primes gives the stronger form of this implication.
-/
theorem rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne :
    {n : ℕ | Squarefree (mersenne n)}.Infinite →
      {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite := by
  sorry

end Mersenne

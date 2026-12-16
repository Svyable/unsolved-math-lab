/-
  Erdős #30 — Joint 2 insertion-matching arithmetic core
  (research, internal; NO ε, NO δ, NO D-gap, NO coefficient claimed).

  Core-only Lean (no Mathlib import): the scalar composition layer.
  Set-theoretic inputs are explicit hypotheses, proved in writing in
  INSERTION-MATCHING-JOINT2.md and verified exactly in
  insertion_matching_check.py:

  A Sidon (pairwise sums a+b, a≤b, distinct), x ∉ A.
  Ordinary conflicts T(x) = {(a,b,c) ∈ A³ : b ≤ c, x + a = b + c}, C = |T|.
  Reflected conflict R(x) = {(b,c) : b ≤ c, b + c = 2x}, |R| ≤ 1 (separate).
  Each e ∈ A lies in ≤ 2 ordinary conflicts (≤1 singleton-side, ≤1 pair-side),
  so with ν = max matching size of the conflict-overlap graph, the ordinary
  deletion cost is τ' = C - ν (Gallai edge cover, written), and total cost
  τ = τ' + ε, ε ∈ {0,1} (reflected arithmetic, separate).
  Localized: n = #{a ∈ A : 0 < |x-a| ≤ H}, P = #{such a : |x-a| ∈ A-A},
  D = #{1 ≤ d ≤ H : d ∉ A-A}; written inputs P ≤ 2C and n ≤ P + 2D.
-/

namespace InsertionMatching

/-- **Deletion-cost bounds (composition).** From `τ' = C - ν`, `2ν ≤ C`
    (matching), and reflected `τ' ≤ τ ≤ τ' + 1`: `C ≤ 2τ'`, so matching
    can at most halve the conflict count, and `τ ≤ C + 1`. -/
theorem deletion_cost_bounds {C nu taup tau : Nat}
    (h : taup = C - nu) (hmatch : 2 * nu ≤ C)
    (hlo : taup ≤ tau) (hhi : tau ≤ taup + 1) :
    C ≤ 2 * taup ∧ taup ≤ tau ∧ tau ≤ C + 1 := by
  omega

/-- **Localized hole bound (composition).** Written inputs `P ≤ 2C`
    (each present-distance neighbour maps to an ordinary conflict, each
    conflict has ≤ 2 preimages) and `n ≤ P + 2D` (each missing short
    distance excludes ≤ 2 neighbours), with `C ≤ 2τ'`, give
    `n ≤ 2D + 4τ'`, i.e. `4τ' ≥ n - 2D` in integer form. -/
theorem localized_hole_bound {n P D C taup : Nat}
    (hP : P ≤ 2 * C) (hn : n ≤ P + 2 * D) (hC : C ≤ 2 * taup) :
    n ≤ 2 * D + 4 * taup := by
  omega

/-- **Cheap-hole ⇒ D-gap arithmetic (contrapositive form).** If a hole in a
    dense neighbourhood (`n` large) is cheap (`τ' ≤ T`), then missing short
    distances are forced: `n ≤ 2D + 4T`. This is only arithmetic: supplying
    a cheap hole inside the forced profile is the open gate (see report:
    `τ' ≥ P/4` makes the deduction circular without an independent
    cheap-hole existence theorem). -/
theorem cheap_hole_forces_missing {n P D C taup T : Nat}
    (hP : P ≤ 2 * C) (hn : n ≤ P + 2 * D) (hC : C ≤ 2 * taup)
    (hcheap : taup ≤ T) :
    n ≤ 2 * D + 4 * T := by
  omega

/-- **Degree bound composition.** Singleton-side ≤ 1 and pair-side ≤ 1 give
    ordinary degree ≤ 2; adding the unique reflected conflict gives ≤ 3.
    Sharp: Bose–Chowla p=31, x=599, element 0 (checker). -/
theorem degree_bound {sing pair refl : Nat}
    (hs : sing ≤ 1) (hp : pair ≤ 1) (hr : refl ≤ 1) :
    sing + pair ≤ 2 ∧ sing + pair + refl ≤ 3 := by
  omega

/-- Boundary arithmetic: the sharp degree-3 example's three equations
    (599+0=264+335, 599+710=0+1309, 2·599=0+1198), and matching
    saturation values `C=4, ν=2, τ'=2` / `C=5, ν=2, τ'=3` showing
    `C ≤ 2τ'` cannot be improved in general. -/
theorem boundary_examples :
    599 + 0 = 264 + 335 ∧ 599 + 710 = 0 + 1309 ∧ 2 * 599 = 0 + 1198
    ∧ 4 - 2 = 2 ∧ 5 - 2 = 3 ∧ ¬ (5 ≤ 2 * 2) := by
  decide

/-- Falsifier arithmetic shadow: non-Sidon `A=[0..6]` has ordinary degree 5
    at x=-2 and four reflected pairs for 2x=6 (checker); the degree and
    reflected-uniqueness hypotheses cannot be dropped. Here: 5 > 2, 4 > 1. -/
theorem falsifier_arithmetic : ¬ (5 ≤ 2) ∧ ¬ (4 ≤ 1) := by
  decide

#print axioms deletion_cost_bounds
#print axioms localized_hole_bound
#print axioms cheap_hole_forces_missing
#print axioms degree_bound
#print axioms boundary_examples

end InsertionMatching

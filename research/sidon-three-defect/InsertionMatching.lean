import Mathlib

/-! # Single-insertion matching: the cyclic combinatorics

Written source: Svyable/unsolved-math-lab, branch
`research/sidon-three-defect-stability`, commit
`f2ca19b4ce604aa3f570b3332501072c819751fe`,
`research/sidon-three-defect/INSERTION-INTEGRATED.md`
("Matching and witness charges").

These are the matching lemmas that the integrated rigidity argument uses
as inputs: from the perfect-difference property, every `y ∈ D` determines a
unique ordered pair `(u, w)` with `u - w = x - y` (mod `v`); swapping `y`
and `u` preserves `w`, so `y ↦ u` is an involution; distinct orbits have
distinct witnesses (unordered modular sums of `D` are unique); and no
witness equals its own endpoints (otherwise `x ∈ D`).

The intact-orbit counting (`≥ m - 4d` intact vertices) and the
threshold-count / discrepancy estimates are NOT proved here; they are
explicit hypotheses of `integrated_squared_bound` in
`InsertionRigidity.lean`.  This file proves only the pure matching
combinatorics, from the perfect-difference hypothesis.
-/

namespace InsertionMatching

variable {v : ℕ} {D : Finset (ZMod v)} {x : ZMod v} (hx : x ∉ D)
  (hperf : ∀ r : ZMod v, r ≠ 0 →
    ∃! p : ZMod v × ZMod v, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 - p.2 = r)

/-- Every `y ∈ D` determines a unique ordered pair `(u, w)` of marks of `D`
with `u - w = x - y`, since `x - y ≠ 0` for `x ∉ D`. -/
theorem diff_pair_exists_unique {y : ZMod v} (hy : y ∈ D) :
    ∃! p : ZMod v × ZMod v, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 - p.2 = x - y := by
  apply hperf
  intro hxy
  apply hx
  have h : x = y := sub_eq_zero.mp hxy
  rw [h]
  exact hy

/-- Swapping `y` and `u` preserves the witness: if `u - w = x - y` then
`y - w = x - u`.  Hence `y ↦ u` is an involution (allowing singleton
orbits). -/
theorem matching_involution_step {y u w : ZMod v}
    (h : u - w = x - y) : y - w = x - u := by
  linear_combination h

/-- Unordered modular sums of a perfect difference set are unique: if
`y₁ + u₁ = y₂ + u₂` with all four marks in `D`, then the two pairs agree
as multisets.  The point is that `y₁ - y₂ = u₂ - u₁`, so a disagreement
would give two ordered representations of one nonzero residue. -/
theorem unordered_sum_unique {y₁ u₁ y₂ u₂ : ZMod v}
    (hy₁ : y₁ ∈ D) (hu₁ : u₁ ∈ D) (hy₂ : y₂ ∈ D) (hu₂ : u₂ ∈ D)
    (hsum : y₁ + u₁ = y₂ + u₂) :
    (y₁ = y₂ ∧ u₁ = u₂) ∨ (y₁ = u₂ ∧ u₁ = y₂) := by
  by_cases h : y₁ = y₂
  · left
    refine ⟨h, ?_⟩
    have hsum' : y₁ + u₁ = y₁ + u₂ := by rw [h] at hsum; exact hsum
    exact add_left_cancel hsum'
  · right
    have hr : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr h
    have hdiff : y₁ - y₂ = u₂ - u₁ := by linear_combination hsum
    have huniq := hperf (y₁ - y₂) hr
    have heq : (y₁, y₂) = (u₂, u₁) :=
      huniq.unique ⟨hy₁, hy₂, rfl⟩ ⟨hu₂, hu₁, hdiff.symm⟩
    rw [Prod.mk.injEq] at heq
    exact ⟨heq.1, heq.2.symm⟩

/-- Distinct orbits have distinct witnesses: if two `y`'s share a witness
`w`, then their orbits agree as multisets. -/
theorem witness_unique {y₁ u₁ w y₂ u₂ : ZMod v}
    (hy₁ : y₁ ∈ D) (hu₁ : u₁ ∈ D) (hw : w ∈ D)
    (hy₂ : y₂ ∈ D) (hu₂ : u₂ ∈ D)
    (h1 : u₁ - w = x - y₁) (h2 : u₂ - w = x - y₂) :
    (y₁ = y₂ ∧ u₁ = u₂) ∨ (y₁ = u₂ ∧ u₁ = y₂) := by
  have hs1 : y₁ + u₁ = x + w := by linear_combination h1
  have hs2 : y₂ + u₂ = x + w := by linear_combination h2
  exact unordered_sum_unique hy₁ hu₁ hy₂ hu₂ (by rw [hs1, hs2])

/-- No witness equals its own endpoints: `w ≠ y` and `w ≠ u`, since either
equality would force `x ∈ D`. -/
theorem witness_ne {y u w : ZMod v}
    (hy : y ∈ D) (hu : u ∈ D) (hw : w ∈ D)
    (h : u - w = x - y) : w ≠ y ∧ w ≠ u := by
  constructor
  · intro hwy
    rw [hwy] at h
    have hux : u = x := by linear_combination h
    subst hux
    exact hx hu
  · intro hwu
    rw [hwu, sub_self] at h
    have hxy : x = y := sub_eq_zero.mp h.symm
    subst hxy
    exact hx hy

#print axioms diff_pair_exists_unique
#print axioms matching_involution_step
#print axioms unordered_sum_unique
#print axioms witness_unique
#print axioms witness_ne

end InsertionMatching

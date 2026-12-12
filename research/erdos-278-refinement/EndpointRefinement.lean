/-
Copyright (c) 2026. Released under the Apache 2.0 license.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Injective endpoint refinement preserves covered cardinality

This is the one-coordinate transport step for the K_(3,b) finite-product model.
The outside-coordinate activity may be arbitrary. Nonincident cylinders are
represented by a Boolean flag which covers a whole fiber.

The main theorem concerns an actual finite union of products, not just the
number of active labels. It does not yet prove the graph matching-polynomial
formula, simultaneous refinement at all vertices, CRT, or a density theorem.

The finite-image and saturation principles are prior-art donor mechanisms
(StanfordLeanClub's Erdős 278 v12 Theorem 4.1 and Schroeder's local-saturation
framework). This file is a formal transport component, not a priority claim.
-/

open scoped BigOperators

namespace Erdos278Refinement

variable {E Ω V : Type*}
variable [DecidableEq E] [DecidableEq Ω] [DecidableEq V] [Fintype V]

/-- An injective relabeling on all incident edges has at least as many distinct
labels on every active subset. -/
theorem image_card_le_of_injOn
    (S T : Finset E) (hTS : T ⊆ S) (f g : E → V)
    (hg : Set.InjOn g (S : Set E)) :
    (T.image f).card ≤ (T.image g).card := by
  have hgT : Set.InjOn g (T : Set E) := by
    intro a ha b hb hab
    exact hg (hTS ha) (hTS hb) hab
  calc
    (T.image f).card ≤ T.card := Finset.card_image_le
    _ = (T.image g).card := (Finset.card_image_of_injOn hgT).symm

/-- A saturated fiber is already covered by a nonincident cylinder.
Otherwise its covered values are precisely the active incident labels. -/
def fiber (T : Finset E) (saturated : Bool) (f : E → V) : Finset V :=
  if saturated = true then Finset.univ else T.image f

theorem mem_fiber (T : Finset E) (saturated : Bool) (f : E → V) (v : V) :
    v ∈ fiber T saturated f ↔
      saturated = true ∨ ∃ e ∈ T, f e = v := by
  cases saturated <;> simp [fiber, Finset.mem_image]

theorem fiber_card_le
    (S T : Finset E) (hTS : T ⊆ S) (saturated : Bool) (f g : E → V)
    (hg : Set.InjOn g (S : Set E)) :
    (fiber T saturated f).card ≤ (fiber T saturated g).card := by
  cases saturated with
  | false => simpa [fiber] using image_card_le_of_injOn S T hTS f g hg
  | true => simp [fiber]

/-- A subset of the actual product Ω × V, assembled from its disjoint fibers. -/
def covered (X : Finset Ω) (active : Ω → Finset E)
    (whole : Ω → Bool) (f : E → V) : Finset (Ω × V) :=
  X.biUnion (fun x => (fiber (active x) (whole x) f).image (fun v => (x, v)))

theorem mem_covered (X : Finset Ω) (active : Ω → Finset E)
    (whole : Ω → Bool) (f : E → V) (x : Ω) (v : V) :
    (x, v) ∈ covered X active whole f ↔
      x ∈ X ∧ (whole x = true ∨ ∃ e ∈ active x, f e = v) := by
  constructor
  · intro h
    obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨w, hw, hp⟩ := Finset.mem_image.mp h
    have hyx : y = x := congrArg Prod.fst hp
    have hwv : w = v := congrArg Prod.snd hp
    subst y
    subst w
    exact ⟨hy, (mem_fiber _ _ _ _).mp hw⟩
  · rintro ⟨hx, hv⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨x, hx, Finset.mem_image.mpr ?_⟩
    exact ⟨v, (mem_fiber _ _ _ _).mpr hv, rfl⟩

/-- Covered cardinality is exactly the sum over the disjoint outside fibers. -/
theorem card_covered (X : Finset Ω) (active : Ω → Finset E)
    (whole : Ω → Bool) (f : E → V) :
    (covered X active whole f).card =
      ∑ x ∈ X, (fiber (active x) (whole x) f).card := by
  have hd : (X : Set Ω).PairwiseDisjoint
      (fun x => (fiber (active x) (whole x) f).image (fun v => (x, v))) := by
    intro x _hx y _hy hxy
    apply Finset.disjoint_left.mpr
    intro z hz₁ hz₂
    obtain ⟨v, _hv, hvz⟩ := Finset.mem_image.mp hz₁
    obtain ⟨w, _hw, hwz⟩ := Finset.mem_image.mp hz₂
    have hxz : x = z.1 := congrArg Prod.fst hvz
    have hyz : y = z.1 := congrArg Prod.fst hwz
    exact hxy (hxz.trans hyz.symm)
  rw [covered, Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro x _hx
  exact Finset.card_image_of_injective _ (by
    intro v w hvw
    exact congrArg Prod.snd hvw)

/-- Global finite covered cardinality cannot decrease under an injective
relabeling of the incident edges. Saturated fibers are retained exactly. -/
theorem covered_card_le
    (X : Finset Ω) (S : Finset E) (active : Ω → Finset E)
    (whole : Ω → Bool) (f g : E → V)
    (hactive : ∀ x ∈ X, active x ⊆ S)
    (hg : Set.InjOn g (S : Set E)) :
    (covered X active whole f).card ≤ (covered X active whole g).card := by
  rw [card_covered, card_covered]
  exact Finset.sum_le_sum (fun x hx =>
    fiber_card_le S (active x) (hactive x hx) (whole x) f g hg)

/-- The incident edges active at one outside assignment. -/
def activeAt (S : Finset E) (active : E → Ω → Bool) (x : Ω) : Finset E :=
  S.filter (fun e => active e x = true)

/-- The actual union of cylinders.

The first term is the union of all nonincident cylinders, represented as whole
fibers. Each term of the second union is an incident cylinder: its outside
condition is fixed and the replaced coordinate equals its endpoint label.
-/
def cylinderUnion (X : Finset Ω) (S : Finset E)
    (active : E → Ω → Bool) (whole : Ω → Bool) (f : E → V) : Finset (Ω × V) :=
  ((X.filter (fun x => whole x = true)).product (Finset.univ : Finset V)) ∪
    S.biUnion (fun e =>
      (X.filter (fun x => active e x = true)).product {f e})

theorem mem_cylinderUnion (X : Finset Ω) (S : Finset E)
    (active : E → Ω → Bool) (whole : Ω → Bool) (f : E → V) (x : Ω) (v : V) :
    (x, v) ∈ cylinderUnion X S active whole f ↔
      x ∈ X ∧ (whole x = true ∨
        ∃ e ∈ S, active e x = true ∧ f e = v) := by
  simp only [cylinderUnion, Finset.mem_union, Finset.mem_product,
    Finset.mem_filter, Finset.mem_univ, and_true, Finset.mem_biUnion,
    Finset.mem_singleton]
  constructor
  · rintro (⟨hx, hw⟩ | ⟨e, he, ⟨hx, ha⟩, hv⟩)
    · exact ⟨hx, Or.inl hw⟩
    · exact ⟨hx, Or.inr ⟨e, he, ha, hv.symm⟩⟩
  · rintro ⟨hx, hw | ⟨e, he, ha, hv⟩⟩
    · exact Or.inl ⟨hx, hw⟩
    · exact Or.inr ⟨e, he, ⟨hx, ha⟩, hv.symm⟩

/-- The fiber representation equals the original finite union of cylinders. -/
theorem cylinderUnion_eq_covered (X : Finset Ω) (S : Finset E)
    (active : E → Ω → Bool) (whole : Ω → Bool) (f : E → V) :
    cylinderUnion X S active whole f =
      covered X (activeAt S active) whole f := by
  apply Finset.ext
  intro p
  rcases p with ⟨x, v⟩
  rw [mem_cylinderUnion, mem_covered]
  simp only [activeAt, Finset.mem_filter, and_assoc]

/-- One-coordinate endpoint refinement for an actual union of cylinders. -/
theorem cylinderUnion_card_le
    (X : Finset Ω) (S : Finset E) (active : E → Ω → Bool)
    (whole : Ω → Bool) (f g : E → V)
    (hg : Set.InjOn g (S : Set E)) :
    (cylinderUnion X S active whole f).card ≤
      (cylinderUnion X S active whole g).card := by
  rw [cylinderUnion_eq_covered, cylinderUnion_eq_covered]
  apply covered_card_le X S (activeAt S active) whole f g
  · intro x _hx
    exact Finset.filter_subset _ _
  · exact hg

/-- Capacity guarantees a relabeling which is injective on all incident edges,
preserves every label outside that incident set, and does not reduce the actual
covered cardinality. No nonemptiness assumption on V is needed: f supplies the
unchanged labels outside S. -/
theorem exists_injective_refinement
    (X : Finset Ω) (S : Finset E) (active : E → Ω → Bool)
    (whole : Ω → Bool) (f : E → V)
    (hcap : S.card ≤ Fintype.card V) :
    ∃ g : E → V, Set.InjOn g (S : Set E) ∧
      (∀ e, e ∉ S → g e = f e) ∧
      (cylinderUnion X S active whole f).card ≤
        (cylinderUnion X S active whole g).card := by
  classical
  have hcap' : S.card ≤ (Finset.univ : Finset V).card := by
    simpa using hcap
  obtain ⟨T, _hT, hcard⟩ := Finset.exists_subset_card_eq hcap'
  let equiv : S ≃ T := Finset.equivOfCardEq hcard.symm
  let g : E → V := fun e =>
    if he : e ∈ S then (equiv ⟨e, he⟩).val else f e
  have hg : Set.InjOn g (S : Set E) := by
    intro a ha b hb hab
    have heq : equiv ⟨a, ha⟩ = equiv ⟨b, hb⟩ := by
      apply Subtype.ext
      simpa [g, ha, hb] using hab
    exact congrArg Subtype.val (equiv.injective heq)
  refine ⟨g, hg, ?_, cylinderUnion_card_le X S active whole f g hg⟩
  intro e he
  simp [g, he]

/- Negative control: without injectivity a replacement can reduce coverage. -/
example :
    (cylinderUnion (Finset.univ : Finset Unit) (Finset.univ : Finset Bool)
      (fun _ _ => true) (fun _ => false) (fun e => e)).card = 2 := by decide

example :
    (cylinderUnion (Finset.univ : Finset Unit) (Finset.univ : Finset Bool)
      (fun _ _ => true) (fun _ => false) (fun _ => false)).card = 1 := by decide

/- Whole-fiber control: a nonincident cylinder keeps the full fiber covered. -/
example :
    (cylinderUnion (Finset.univ : Finset Unit) (Finset.univ : Finset Bool)
      (fun _ _ => true) (fun _ => true) (fun _ => false)).card = 2 := by decide

#print axioms cylinderUnion_card_le
#print axioms exists_injective_refinement

end Erdos278Refinement

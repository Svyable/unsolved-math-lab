import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold

set_option warningAsError true

namespace Svyable.HallCut

/-- Every admissible real slot is below N; k new slots model unpaid unit rows. -/
def dummy (N k : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun d => N + d)

theorem mem_dummy {N k a : ℕ} :
    a ∈ dummy N k ↔ N ≤ a ∧ a < N + k := by
  constructor
  · intro h
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
    have := Finset.mem_range.mp hd
    omega
  · intro h
    exact Finset.mem_image.mpr
      ⟨a-N, Finset.mem_range.mpr (by omega), by omega⟩

theorem dummy_card (N k : ℕ) : (dummy N k).card = k := by
  unfold dummy
  rw [Finset.card_image_of_injective _ (by
    intro a b h
    omega), Finset.card_range]

theorem real_dummy_disjoint {ι : Type} [DecidableEq ι]
    (t : ι → Finset ℕ) (N k : ℕ)
    (ht : ∀ i a, a ∈ t i → a < N) (s : Finset ι) :
    Disjoint (s.biUnion t) (dummy N k) := by
  apply Finset.disjoint_left.mpr
  intro a ha hd
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
  have h₁ := ht i a hi
  have h₂ := (mem_dummy.mp hd).1
  omega

/-- EXACT cut criterion. Unit rows may use a distinct eligible real slot
or a distinct unpaid slot. The deficit of every row subset is at most k
iff an assignment with at most k unpaid rows exists. No assertion about
indivisible larger weights or realization of a geometric configuration. -/
theorem hall_with_excess {ι : Type} [DecidableEq ι]
    (t : ι → Finset ℕ) (N k : ℕ)
    (ht : ∀ i a, a ∈ t i → a < N) :
    (∀ s : Finset ι, s.card ≤ (s.biUnion t).card + k) ↔
      ∃ f : ι → ℕ, Function.Injective f ∧
        ∀ i, f i ∈ t i ∨ f i ∈ dummy N k := by
  constructor
  · intro h
    let u (i : ι) := t i ∪ dummy N k
    have hhall : ∀ s : Finset ι, s.card ≤ (s.biUnion u).card := by
      intro s
      by_cases hs : s = ∅
      · simp [hs]
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        have hsub : s.biUnion t ∪ dummy N k ⊆ s.biUnion u := by
          intro a ha
          rcases Finset.mem_union.mp ha with hreal | hfree
          · obtain ⟨j, hj, hja⟩ := Finset.mem_biUnion.mp hreal
            exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_union.mpr (Or.inl hja)⟩
          · exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union.mpr (Or.inr hfree)⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint (real_dummy_disjoint t N k ht s),
          dummy_card] at hc
        exact (h s).trans hc
    obtain ⟨f, hf, hm⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective u).mp hhall
    exact ⟨f, hf, fun i => Finset.mem_union.mp (hm i)⟩
  · rintro ⟨f, hf, hm⟩ s
    have hsub : s.image f ⊆ s.biUnion t ∪ dummy N k := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      rcases hm i with hr | hd
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨i, hi, hr⟩))
      · exact Finset.mem_union.mpr (Or.inr hd)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf,
      Finset.card_union_of_disjoint (real_dummy_disjoint t N k ht s), dummy_card] at hc
    exact hc

/-- The maximum positive cut deficit, not the deficit of the whole graph. -/
def deficiency {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → Finset ℕ) : ℕ :=
  (Finset.univ : Finset ι).powerset.sup (fun s => s.card - (s.biUnion t).card)

theorem deficiency_le_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → Finset ℕ) (k : ℕ) :
    deficiency t ≤ k ↔ ∀ s : Finset ι, s.card ≤ (s.biUnion t).card + k := by
  unfold deficiency
  rw [Finset.sup_le_iff]
  constructor
  · intro h s
    have hm : s ∈ (Finset.univ : Finset ι).powerset :=
      Finset.mem_powerset.mpr (Finset.subset_univ s)
    have hh := h s hm
    omega
  · intro h s _
    have hh := h s
    omega

/-- Exact optimum for the unit-slot relaxation. Both implications are checked
against the same eligibility relation, never against unrelated assignments. -/
theorem exact_cut_excess {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → Finset ℕ) (N k : ℕ)
    (ht : ∀ i a, a ∈ t i → a < N) :
    deficiency t ≤ k ↔ ∃ f : ι → ℕ, Function.Injective f ∧
      ∀ i, f i ∈ t i ∨ f i ∈ dummy N k :=
  (deficiency_le_iff t k).trans (hall_with_excess t N k ht)

theorem optimum_attained {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → Finset ℕ) (N : ℕ) (ht : ∀ i a, a ∈ t i → a < N) :
    ∃ f : ι → ℕ, Function.Injective f ∧
      ∀ i, f i ∈ t i ∨ f i ∈ dummy N (deficiency t) :=
  (exact_cut_excess t N (deficiency t) ht).mp (Nat.le_refl _)

theorem smaller_budget_impossible {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → Finset ℕ) (N k : ℕ) (ht : ∀ i a, a ∈ t i → a < N)
    (h : k < deficiency t) :
    ¬ ∃ f : ι → ℕ, Function.Injective f ∧
      ∀ i, f i ∈ t i ∨ f i ∈ dummy N k := by
  intro hf
  have hh := (exact_cut_excess t N k ht).mpr hf
  omega

/-- Positive and boundary controls use the same cut definitions. -/
theorem proper_cut_control :
    let t : Fin 3 → Finset ℕ := fun i => if i.val < 2 then {0} else {1, 2}
    deficiency t = 1 := by
  decide

theorem zero_cut_control :
    deficiency (fun i : Fin 3 => ({i.val} : Finset ℕ)) = 0 := by
  decide

theorem empty_cut_control :
    deficiency (fun _ : Fin 0 => (∅ : Finset ℕ)) = 0 := by
  decide

/-- Three indivisible weight-two rows on two budget-three sites.
Every split has either at least four units on the first site or at least
four on the second. This is a counterexample to treating split unit
feasibility as feasibility of whole-row assignment. -/
theorem indivisible_control (left : ℕ) (h : left ≤ 3) :
    1 ≤ (2*left-3) + (2*(3-left)-3) := by omega

#print axioms mem_dummy
#print axioms dummy_card
#print axioms real_dummy_disjoint
#print axioms hall_with_excess
#print axioms deficiency_le_iff
#print axioms exact_cut_excess
#print axioms optimum_attained
#print axioms smaller_budget_impossible
#print axioms proper_cut_control
#print axioms zero_cut_control
#print axioms empty_cut_control
#print axioms indivisible_control

end Svyable.HallCut

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic

/-!
# Finite matching from paired witnesses
The deterministic Hall reduction is extracted from the first section of
Cinna Davis's written spanning-hypercube argument (Erdős #1035).
It does not assume or establish the paper's probabilistic construction.
-/

open scoped BigOperators
open Finset

namespace PairedHall

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

noncomputable def contained (N : A → Finset B) (J : Finset B) : Finset A :=
  open Classical in univ.filter fun a => N a ⊆ J

noncomputable def meets (N : A → Finset B) (S : Finset B) : Finset A :=
  open Classical in univ.filter fun a => ∃ b ∈ N a, b ∈ S

omit [Fintype B] in
lemma mem_contained {N : A → Finset B} {J : Finset B} {a : A} :
    a ∈ contained N J ↔ N a ⊆ J := by
  classical
  simp [contained]

omit [Fintype B] in
lemma mem_meets {N : A → Finset B} {S : Finset B} {a : A} :
    a ∈ meets N S ↔ ∃ b ∈ N a, b ∈ S := by
  classical
  simp [meets]

lemma complement_cards (N : A → Finset B) (J : Finset B) :
    (contained N J).card + (meets N (univ \ J)).card = Fintype.card A := by
  classical
  have h : univ.filter (fun a => ¬ N a ⊆ J) = meets N (univ \ J) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_meets, mem_sdiff]
    simp [Finset.subset_iff]
  rw [← h]
  simpa [contained] using (Finset.card_filter_add_card_filter_not (s := (univ : Finset A)) (fun a => N a ⊆ J))

/-- For a finite population of roles, each of which carries a distribution
of ordered pairs confined to its list, pair mass counts roles touching a cut
from below. The same statistic counts contained roles from above. -/
theorem weightedCuts (N : A → Finset B) (w : A → B × B → ℝ) (m : ℝ)
    (w0 : ∀ a q, 0 ≤ w a q)
    (support : ∀ a q, w a q ≠ 0 → q.1 ∈ N a ∧ q.2 ∈ N a)
    (mass : ∀ a, m ≤ ∑ q, w a q) (mass_le : ∀ a, (∑ q, w a q) ≤ 1)
    (J S : Finset B) :
    m * ((contained N J).card : ℝ) ≤ ∑ a, ∑ q ∈ J ×ˢ J, w a q ∧
      (∑ a, ∑ q ∈ univ.filter (fun q : B × B => q.1 ∈ S ∨ q.2 ∈ S), w a q)
        ≤ ((meets N S).card : ℝ) := by
  classical
  constructor
  · calc
      _ = ∑ _a ∈ contained N J, m := by simp [mul_comm]
      _ ≤ ∑ a ∈ contained N J, ∑ q ∈ J ×ˢ J, w a q := by
        apply sum_le_sum
        intro a ha
        have haJ := mem_contained.mp ha
        have h : (∑ q ∈ J ×ˢ J, w a q) = ∑ q, w a q := by
          apply sum_subset (subset_univ _)
          intro q _ hq
          by_contra hw
          exact hq (mem_product.mpr ⟨haJ (support a q hw).1,haJ (support a q hw).2⟩)
        rw [h]
        exact mass a
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => sum_nonneg fun q _ => w0 a q)
  · let P := univ.filter (fun q : B × B => q.1 ∈ S ∨ q.2 ∈ S)
    change (∑ a ∈ univ, ∑ q ∈ P, w a q) ≤ _
    have h : (∑ a ∈ meets N S, ∑ q ∈ P, w a q) = ∑ a ∈ univ, ∑ q ∈ P, w a q := by
      apply sum_subset (subset_univ _)
      intro a _ ha
      apply sum_eq_zero
      intro q hq
      by_contra hw
      have hm := support a q hw
      rcases (mem_filter.mp hq).2 with hq|hq
      · exact ha (mem_meets.mpr ⟨q.1,hm.1,hq⟩)
      · exact ha (mem_meets.mpr ⟨q.2,hm.2,hq⟩)
    rw [← h]
    calc
      _ ≤ ∑ a ∈ meets N S, (1 : ℝ) := by
        apply sum_le_sum
        intro a _
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ => w0 a q)).trans (mass_le a)
      _ = _ := by simp

/-- Small label sets are controlled by containment, large sets by the
complement's hit count. The very-small-hit lower bound may be established
one label at a time. -/
theorem exists_injective_of_banded_cuts (N : A → Finset B)
    (balanced : Fintype.card A = Fintype.card B) (t : ℕ)
    (small : ∀ J : Finset B, 2 * J.card ≤ Fintype.card B → (contained N J).card ≤ J.card)
    (middle : ∀ S : Finset B, t ≤ S.card → 2 * S.card ≤ Fintype.card B → S.card ≤ (meets N S).card)
    (single : ∀ b : B, t ≤ (meets N {b}).card) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, f a ∈ N a := by
  classical
  have hcut (J : Finset B) : (contained N J).card ≤ J.card := by
    by_cases hJ : 2 * J.card ≤ Fintype.card B
    · exact small J hJ
    · let S : Finset B := univ \ J
      have hsum : S.card + J.card = Fintype.card B := by
        dsimp [S]
        rw [card_sdiff_of_subset (subset_univ _), ← card_univ (α := B)]
        exact Nat.sub_add_cancel (card_le_univ J)
      have hS : S.card ≤ (meets N S).card := by
        by_cases ht : t ≤ S.card
        · exact middle S ht (by omega)
        · by_cases he : S.Nonempty
          · obtain ⟨b,hb⟩ := he
            have hi : meets N {b} ⊆ meets N S := by
              intro a ha
              obtain ⟨c,hcn,hc⟩ := mem_meets.mp ha
              have hc' : c=b := mem_singleton.mp hc
              exact mem_meets.mpr ⟨c,hcn,hc' ▸ hb⟩
            exact (Nat.le_of_lt (by omega : S.card < t)).trans ((single b).trans (card_le_card hi))
          · simp [Finset.not_nonempty_iff_eq_empty.mp he]
      have hc := complement_cards N J
      change (contained N J).card + (meets N S).card = Fintype.card A at hc
      omega
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp
  intro T
  apply (card_le_card (s := T) (t := contained N (T.biUnion N)) ?_).trans (hcut _)
  intro a ha
  exact mem_contained.mpr fun b hb => mem_biUnion.mpr ⟨a,ha,hb⟩

/-- The solver-facing form: a feasible nonnegative pair table is enough.
No random construction or pointwise per-label marginal assumption is baked in. -/
theorem exists_injective_of_pair_certificate (N : A → Finset B)
    (balanced : Fintype.card A = Fintype.card B) (t : ℕ)
    (m : ℝ) (hm : 0 < m) (w : A → B × B → ℝ)
    (w0 : ∀ a q, 0 ≤ w a q)
    (support : ∀ a q, w a q ≠ 0 → q.1 ∈ N a ∧ q.2 ∈ N a)
    (mass : ∀ a, m ≤ ∑ q, w a q) (mass_le : ∀ a, (∑ q, w a q) ≤ 1)
    (small : ∀ J : Finset B, 2 * J.card ≤ Fintype.card B →
      (∑ a, ∑ q ∈ J ×ˢ J, w a q) ≤ m * (J.card : ℝ))
    (middle : ∀ S : Finset B, t ≤ S.card → 2 * S.card ≤ Fintype.card B →
      (S.card : ℝ) ≤ ∑ a, ∑ q ∈ univ.filter (fun q : B × B => q.1 ∈ S ∨ q.2 ∈ S), w a q)
    (single : ∀ b : B, t ≤ (meets N {b}).card) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, f a ∈ N a := by
  apply exists_injective_of_banded_cuts N balanced t _ _ single
  · intro J hJ
    have hc := (weightedCuts N w m w0 support mass mass_le J ∅).1.trans (small J hJ)
    exact_mod_cast le_of_mul_le_mul_left hc hm
  · intro S ht hS
    have hc := (middle S ht hS).trans (weightedCuts N w m w0 support mass mass_le ∅ S).2
    exact_mod_cast hc

#print axioms exists_injective_of_pair_certificate
#print axioms complement_cards
#print axioms weightedCuts
#print axioms exists_injective_of_banded_cuts

end PairedHall

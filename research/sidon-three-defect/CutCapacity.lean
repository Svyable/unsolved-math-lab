import Mathlib.Data.Finset.Card

namespace SidonCutCapacity

variable {V E D : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq D]

/-- Exact two-endpoint deletion count. Each internal edge is counted twice
in the two endpoint counts, and must be subtracted once. -/
theorem deletion_count (G : Finset E) (R : Finset V) (s t : E → V) :
    (G.filter (fun e => s e ∈ R ∨ t e ∈ R)).card +
      (G.filter (fun e => s e ∈ R ∧ t e ∈ R)).card =
    (G.filter (fun e => s e ∈ R)).card +
      (G.filter (fun e => t e ∈ R)).card := by
  rw [Finset.filter_or, Finset.filter_and, Finset.card_union_add_card_inter]

/-- If each new distance has an original owner that either wraps or has
a deleted endpoint, distinct new distances fit the exact freed capacity.
The owner label need not be injective on all original edges. -/
theorem distance_capacity (G W : Finset E) (R : Finset V)
    (s t : E → V) (label : E → D) (S : Finset D)
    (h : ∀ d ∈ S, ∃ e, (e ∈ W ∨ (e ∈ G ∧ (s e ∈ R ∨ t e ∈ R))) ∧ label e = d) :
    S.card + (G.filter (fun e => s e ∈ R ∧ t e ∈ R)).card ≤
      W.card + (G.filter (fun e => s e ∈ R)).card +
        (G.filter (fun e => t e ∈ R)).card := by
  classical
  let F := G.filter (fun e => s e ∈ R ∨ t e ∈ R)
  have hs : S ⊆ (W ∪ F).image label := by
    intro d hd
    obtain ⟨e, he, hed⟩ := h d hd
    exact Finset.mem_image.mpr ⟨e, by simpa [F] using he, hed⟩
  have hc : S.card ≤ W.card + F.card :=
    (Finset.card_le_card hs).trans
      ((Finset.card_image_le).trans  (Finset.card_union_le W F))
  have he := deletion_count G R s t
  change S.card ≤ W.card + (G.filter (fun e => s e ∈ R ∨ t e ∈ R)).card at hc
  omega

end SidonCutCapacity

#print axioms SidonCutCapacity.deletion_count
#print axioms SidonCutCapacity.distance_capacity

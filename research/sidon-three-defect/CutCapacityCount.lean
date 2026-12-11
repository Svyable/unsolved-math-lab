import Lean

namespace SidonCutCapacityCount

/-- Count each edge occurrence once if either endpoint is deleted, and
once more if both are deleted. This identity needs no graph assumptions. -/
theorem deletion_count {E : Type} (edges : List E) (p q : E → Bool) :
    (edges.filter (fun e => p e || q e)).length +
      (edges.filter (fun e => p e && q e)).length =
    (edges.filter p).length + (edges.filter q).length := by
  induction edges with
  | nil => simp
  | cons e edges ih =>
    cases hp : p e <;> cases hq : q e <;>
      simp [hp, hq, List.filter_cons] <;> omega

/-- The exact overlap correction, given the distinct-owner capacity
bound. The owner bridge itself is not assumed to follow from this lemma. -/
theorem corrected_capacity {E : Type} (edges : List E) (p q : E → Bool)
    (demand wraps : Nat)
    (owner_bound : demand ≤ wraps + (edges.filter (fun e => p e || q e)).length) :
    demand + (edges.filter (fun e => p e && q e)).length ≤
      wraps + (edges.filter p).length + (edges.filter q).length := by
  have h := deletion_count edges p q
  omega

end SidonCutCapacityCount

#print axioms SidonCutCapacityCount.deletion_count
#print axioms SidonCutCapacityCount.corrected_capacity

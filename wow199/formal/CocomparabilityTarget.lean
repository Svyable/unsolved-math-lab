module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Connectivity
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Tactic

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture199

open SimpleGraph
universe u

/-- Incomparability graph of a strict partial order on the vertex type. -/
def IsCocomparability {α : Type*} (G : SimpleGraph α) : Prop :=
  ∃ r : α → α → Prop, Std.Irrefl r ∧ IsTrans α r ∧
    ∀ x y, G.Adj x y ↔ x ≠ y ∧ ¬r x y ∧ ¬r y x

/-- Exact statement to prove before upstream submission. This is a definition of the target
proposition, not a theorem or an assumed proof. It uses the existing #199 graph definitions. -/
def CocomparabilityTarget : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
    G.Connected → IsCocomparability G →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian

/-- Number of connected components after deleting the chosen vertices. -/
noncomputable def componentsAfterDelete {α : Type u} (G : SimpleGraph α) (S : Finset α) : ℕ :=
  Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent

/-- The cut certificate used by the known cocomparability path-cover theorem. -/
def NoExcessComponents {α : Type u} (G : SimpleGraph α) : Prop :=
  ∀ S : Finset α, componentsAfterDelete G S ≤ S.card + 1

/-- Checked assembly step only: the ordered graph bound and the classical transfer are
explicit assumptions, pending their separate Lean proofs. -/
theorem traceable_of_cutBound_and_transfer {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (cut_bound : ∀ S : Finset α, 2 ≤ componentsAfterDelete G S →
      componentsAfterDelete G S + vertexConnectivity G ≤ largestInducedTreeSize G - 1 + S.card)
    (transfer : NoExcessComponents G → ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  apply transfer
  intro S
  by_cases h : 2 ≤ componentsAfterDelete G S
  · have hc := cut_bound S h
    omega
  · omega

#print axioms traceable_of_cutBound_and_transfer

end WrittenOnTheWallII.GraphConjecture199

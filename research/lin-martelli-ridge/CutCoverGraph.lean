module

public import Mathlib.Logic.Relation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace CutCover

variable {E V F W : Type*}

/-- The walk relation after removing one specified edge, retaining all vertices.
Distinct edges with the same endpoints stay distinct. -/
def AdjAway (l r : E → V) (chosen : E) (u v : V) : Prop :=
  ∃ e, e ≠ chosen ∧ ((u = l e ∧ v = r e) ∨ (u = r e ∧ v = l e))

theorem quotientWalk (l r : E → V) (L R : F → W)
    (edge : E → F) (vertex : V → W) (e : E)
    (hl : ∀ a, vertex (l a) = L (edge a))
    (hr : ∀ a, vertex (r a) = R (edge a))
    (hsingle : ∀ a, edge a = edge e → a = e)
    {u v : V} (walk : Relation.ReflTransGen (AdjAway l r e) u v) :
    Relation.ReflTransGen (AdjAway L R (edge e)) (vertex u) (vertex v) := by
  induction walk with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨d, hd, hstep⟩ := h
    apply ih.tail
    refine ⟨edge d, fun he => hd (hsingle d he), ?_⟩
    rcases hstep with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨(congrArg vertex h₁).trans (hl d), (congrArg vertex h₂).trans (hr d)⟩
    · exact Or.inr ⟨(congrArg vertex h₁).trans (hr d), (congrArg vertex h₂).trans (hl d)⟩

theorem sameSideOfCut (l r : E → V) (e : E) (P : V → Prop)
    (hcut : ∀ d, d ≠ e → (P (l d) ↔ P (r d)))
    {u v : V} (walk : Relation.ReflTransGen (AdjAway l r e) u v) : P u ↔ P v := by
  induction walk with
  | refl => exact Iff.rfl
  | tail _ h ih =>
    obtain ⟨d, hd, hstep⟩ := h
    apply ih.trans
    rcases hstep with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]; exact hcut d hd
    · rw [h₁,h₂]; exact (hcut d hd).symm

/-- An edge with no other edge at one endpoint cannot have a bypass. -/
theorem leaf_noBypass (l r : E → V) (e : E) (hne : l e ≠ r e)
    (hleaf : ∀ d, d ≠ e → l d ≠ l e ∧ r d ≠ l e) :
    ¬ Relation.ReflTransGen (AdjAway l r e) (l e) (r e) := by
  intro h
  exact (Ne.symm hne) ((sameSideOfCut l r e (· = l e)
    (fun d hd => iff_of_false (hleaf d hd).1 (hleaf d hd).2) h).mp rfl)

/-- In the 3-sheet example the distinguished edge has degree one; the second
edge has degree two but connects the same pair of components. -/
theorem threeSheet_bypass :
    Relation.ReflTransGen
      (AdjAway (fun _ : Bool => false) (fun _ : Bool => true) false) false true :=
  .single ⟨true, Bool.noConfusion, Or.inl ⟨rfl,rfl⟩⟩

/-- A finite connected edge-homogeneous simple graph of minimum degree two
has no bridge. Here homogeneity is expressed just for bridge status. -/
theorem noBridge_of_regularCoverGraph [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hdeg : ∀ v, 2 ≤ G.degree v)
    (homogeneous : ∀ a b c d, G.Adj a b → G.Adj c d →
      G.IsBridge s(a,b) → G.IsBridge s(c,d))
    {u v : V} (huv : G.Adj u v) : ¬ G.IsBridge s(u,v) := by
  intro hb
  have ha : G.IsAcyclic := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
    (by
      intro a b hab
      exact homogeneous u v a b huv hab hb)
  obtain ⟨z, hz⟩ := (show G.IsTree from ⟨hc, ha⟩).exists_vert_degree_one_of_nontrivial
  have h := hdeg z
  rw [hz] at h
  exact (by decide : ¬ (2 : ℕ) ≤ 1) h

#print axioms noBridge_of_regularCoverGraph
#print axioms quotientWalk
#print axioms sameSideOfCut
#print axioms leaf_noBypass
#print axioms threeSheet_bypass

end CutCover

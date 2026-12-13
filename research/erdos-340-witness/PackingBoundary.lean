import PackingDual
import Examples
import Interior

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Sidon340.PackingBoundary

open Sidon340.Examples

def A : Nat → Prop := OfList [0,2,3,7]
def T : List WitnessTriple := [(0,2,2),(2,3,3),(3,0,7)]

theorem sidon_A : IsSidon A := by
  unfold IsSidon A OfList
  decide

theorem fresh_no_diagonal : ¬ A 4 ∧ ∀ u, A u → ∀ v, A v → 4+4 ≠ u+v := by
  unfold A OfList
  constructor <;> decide

theorem witnesses_complete (w : WitnessTriple) :
    w ∈ T ↔ Witness A 4 w.1 w.2.1 w.2.2 := by
  rcases w with ⟨a,b,c⟩
  have hcheck : ∀ a ∈ ([0,2,3,7] : List Nat),
      ∀ b ∈ ([0,2,3,7] : List Nat), ∀ c ∈ ([0,2,3,7] : List Nat),
      (b ≤ c ∧ 4+a=b+c) ↔ (a,b,c) ∈ T := by
    unfold T
    decide
  have hvalid : ∀ w ∈ T, Witness A 4 w.1 w.2.1 w.2.2 := by
    unfold T Witness A OfList
    decide
  constructor
  · intro hw
    exact hvalid (a,b,c) hw
  · intro hw
    exact (hcheck a hw.1 b hw.2.1 c hw.2.2.1).mp hw.2.2.2

theorem triple_pairwise_overlap (u v : WitnessTriple) (hu : u ∈ T) (hv : v ∈ T) :
    FiniteCover.Overlap witnessSupport u v := by
  have hcheck : ∀ u ∈ T, ∀ v ∈ T,
      ∃ d ∈ ([0,2,3,7] : List Nat),
        witnessSupport d u = true ∧ witnessSupport d v = true := by
    unfold T witnessSupport
    decide
  obtain ⟨d,_,hdu,hdv⟩ := hcheck u hu v hv
  exact ⟨d,hdu,hdv⟩

/-- No diagonal is present, yet any disjoint packing has at most one member. -/
theorem all_packings_le_one (P : List WitnessTriple)
    (hP : PackingDual.Packing P)
    (hvalid : ∀ w, w ∈ P → Witness A 4 w.1 w.2.1 w.2.2) :
    P.length ≤ 1 := by
  cases P with
  | nil => simp
  | cons a P =>
    cases P with
    | nil => simp
    | cons b Q =>
      have ha : a ∈ a :: b :: Q := by simp
      have hb : b ∈ a :: b :: Q := by simp
      have hne : a ≠ b := by
        intro he
        exact (List.nodup_cons.mp hP.1).1 (by simp [he])
      exact False.elim (hP.2 a ha b hb hne
        (triple_pairwise_overlap a b ((witnesses_complete a).mpr (hvalid a ha))
          ((witnesses_complete b).mpr (hvalid b hb))))

theorem packing_one :
    ∃ P : List WitnessTriple, PackingDual.Packing P ∧
      (∀ w, w ∈ P → Witness A 4 w.1 w.2.1 w.2.2) ∧ P.length = 1 := by
  refine ⟨[(0,2,2)], ?_, ?_, rfl⟩
  · simp [PackingDual.Packing]
  · intro w hw
    apply (witnesses_complete w).mp
    have he : w = (0,2,2) := by simpa using hw
    subst w
    decide

theorem repair_two_and_no_singleton :
    IsSidon (OfList [3,4,7]) ∧
    (∀ d ∈ ([0,2,3,7] : List Nat),
      ¬ IsSidon (OfList ((([0,2,3,7] : List Nat).erase d) ++ [4]))) ∧
    ¬ IsSidon (OfList [0,2,3,4,7]) := by
  unfold IsSidon OfList
  decide

end Sidon340.PackingBoundary

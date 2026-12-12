import SidonMatching

set_option autoImplicit false

namespace Sidon340

private def dedupWitnesses : List WitnessTriple → List WitnessTriple
  | [] => []
  | w :: W => if w ∈ W then dedupWitnesses W else w :: dedupWitnesses W

private theorem mem_dedupWitnesses (w : WitnessTriple) :
    ∀ W, w ∈ dedupWitnesses W ↔ w ∈ W := by
  intro W
  induction W with
  | nil => simp [dedupWitnesses]
  | cons v W ih =>
    simp only [dedupWitnesses]
    split
    next h =>
      rw [ih, List.mem_cons]
      constructor
      · intro hw; exact Or.inr hw
      · intro hw
        rcases hw with hw | hw
        · simpa only [hw] using h
        · exact hw
    next _ => simp only [List.mem_cons, ih]

private theorem nodup_dedupWitnesses : ∀ W, (dedupWitnesses W).Nodup := by
  intro W
  induction W with
  | nil => simp [dedupWitnesses]
  | cons w W ih =>
    simp only [dedupWitnesses]
    split
    next _ => exact ih
    next h =>
      apply List.nodup_cons.mpr
      exact ⟨fun hw => h ((mem_dedupWitnesses w W).mp hw), ih⟩

def triplesBelow (x : Nat) : List WitnessTriple :=
  (List.range x).flatMap fun a =>
    (List.range x).flatMap fun b =>
      (List.range x).map fun c => (a, b, c)

theorem mem_triplesBelow (w : WitnessTriple) (x : Nat) :
    w ∈ triplesBelow x ↔ w.1 < x ∧ w.2.1 < x ∧ w.2.2 < x := by
  unfold triplesBelow
  constructor
  · intro hw
    obtain ⟨a, ha, hrest⟩ := List.mem_flatMap.mp hw
    obtain ⟨b, hb, hrest⟩ := List.mem_flatMap.mp hrest
    obtain ⟨c, hc, heq⟩ := List.mem_map.mp hrest
    have hax := List.mem_range.mp ha
    have hbx := List.mem_range.mp hb
    have hcx := List.mem_range.mp hc
    cases heq
    exact ⟨hax, hbx, hcx⟩
  · intro hw
    apply List.mem_flatMap.mpr
    refine ⟨w.1, List.mem_range.mpr hw.1, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨w.2.1, List.mem_range.mpr hw.2.1, ?_⟩
    apply List.mem_map.mpr
    exact ⟨w.2.2, List.mem_range.mpr hw.2.2, rfl⟩

/-- Finite enumeration, without a decidability hypothesis on the old set. -/
noncomputable def rejectionWitnesses (A : Nat → Prop) (x : Nat) : List WitnessTriple :=
  dedupWitnesses ((triplesBelow x).filter fun w =>
    @decide (Witness A x w.1 w.2.1 w.2.2) (Classical.propDecidable _))

theorem rejectionWitnesses_nodup (A : Nat → Prop) (x : Nat) :
    (rejectionWitnesses A x).Nodup := by
  exact nodup_dedupWitnesses _

theorem mem_rejectionWitnesses {A : Nat → Prop} {x : Nat}
    (hx : Above A x) (w : WitnessTriple) :
    w ∈ rejectionWitnesses A x ↔ Witness A x w.1 w.2.1 w.2.2 := by
  letI : Decidable (Witness A x w.1 w.2.1 w.2.2) := Classical.propDecidable _
  unfold rejectionWitnesses
  rw [mem_dedupWitnesses, List.mem_filter]
  constructor
  · intro h
    exact of_decide_eq_true h.2
  · intro hw
    refine ⟨(mem_triplesBelow w x).mpr ⟨hx w.1 hw.1, hx w.2.1 hw.2.1,
      hx w.2.2 hw.2.2.1⟩, ?_⟩
    exact decide_eq_true hw

/-- The complete finite deletion theorem, with only the intrinsic Sidon and
upper-bound hypotheses. Both extrema and the witness list are constructed. -/
theorem canonical_minimum_deletion {A : Nat → Prop} {x : Nat}
    (hS : IsSidon A) (hx : Above A x) :
    ∃ (k : Nat) (D : List Nat),
      FiniteCover.Matching (FiniteCover.Overlap witnessSupport) (rejectionWitnesses A x) k ∧
      (∀ j, FiniteCover.Matching (FiniteCover.Overlap witnessSupport)
        (rejectionWitnesses A x) j → j ≤ k) ∧
      D.Nodup ∧
      (∀ d, d ∈ D → A d) ∧
      IsSidon (Insert (Delete A (fun d => d ∈ D)) x) ∧
      D.length = (rejectionWitnesses A x).length - k ∧
      (∀ E : List Nat, IsSidon (Insert (Delete A (fun d => d ∈ E)) x) →
        D.length ≤ E.length) := by
  exact minimum_deletion_set_eq_witnesses_sub_maximum_matching hS hx
    (rejectionWitnesses A x) (rejectionWitnesses_nodup A x) (mem_rejectionWitnesses hx)

end Sidon340

import Core
import Matching

set_option autoImplicit false

namespace Sidon340

abbrev WitnessTriple := Nat × Nat × Nat

def witnessSupport (d : Nat) (w : WitnessTriple) : Bool :=
  decide (d = w.1 ∨ d = w.2.1 ∨ d = w.2.2)

theorem witnessSupport_iff (d : Nat) (w : WitnessTriple) :
    witnessSupport d w = true ↔ d = w.1 ∨ d = w.2.1 ∨ d = w.2.2 := by
  simp [witnessSupport]

theorem witness_eq_of_lower {A : Nat → Prop} {x : Nat} {w v : WitnessTriple}
    (hS : IsSidon A) (hw : Witness A x w.1 w.2.1 w.2.2)
    (hv : Witness A x v.1 v.2.1 v.2.2) (hl : w.1 = v.1) : w = v := by
  have hv' : Witness A x w.1 v.2.1 v.2.2 := by simpa only [hl] using hv
  obtain ⟨hb, hc⟩ := lower_endpoint_unique hS hw hv'
  exact Prod.ext hl (Prod.ext hb hc)

private theorem upper_reorient {A : Nat → Prop} {x z : Nat} {w : WitnessTriple}
    (hw : Witness A x w.1 w.2.1 w.2.2) (hz : z = w.2.1 ∨ z = w.2.2) :
    ∃ c, A c ∧ x + w.1 = z + c := by
  rcases hz with hz | hz
  · exact ⟨w.2.2, hw.2.2.1, by rw [hz]; exact hw.2.2.2.2⟩
  · exact ⟨w.2.1, hw.2.1, by rw [hz]; have := hw.2.2.2.2; omega⟩

theorem witness_eq_of_upper {A : Nat → Prop} {x z : Nat} {w v : WitnessTriple}
    (hS : IsSidon A) (hx : Above A x)
    (hw : Witness A x w.1 w.2.1 w.2.2)
    (hv : Witness A x v.1 v.2.1 v.2.2)
    (hwz : z = w.2.1 ∨ z = w.2.2) (hvz : z = v.2.1 ∨ z = v.2.2) :
    w = v := by
  have hzA : A z := by
    rcases hwz with hz | hz
    · simpa only [hz] using hw.2.1
    · simpa only [hz] using hw.2.2.1
  obtain ⟨c, hc, he⟩ := upper_reorient hw hwz
  obtain ⟨c', hc', he'⟩ := upper_reorient hv hvz
  have hl := (upper_endpoint_unique hS hx hzA hw.1 hv.1 hc hc' he he').1
  exact witness_eq_of_lower hS hw hv hl

/-- One ground element can occur in at most two distinct witnesses. -/
theorem three_witnesses_same_vertex {A : Nat → Prop} {x z : Nat}
    {u v w : WitnessTriple} (hS : IsSidon A) (hx : Above A x)
    (hu : Witness A x u.1 u.2.1 u.2.2)
    (hv : Witness A x v.1 v.2.1 v.2.2)
    (hw : Witness A x w.1 w.2.1 w.2.2)
    (hzu : witnessSupport z u = true)
    (hzv : witnessSupport z v = true)
    (hzw : witnessSupport z w = true) :
    u = v ∨ u = w ∨ v = w := by
  have hzu' := (witnessSupport_iff z u).mp hzu
  have hzv' := (witnessSupport_iff z v).mp hzv
  have hzw' := (witnessSupport_iff z w).mp hzw
  rcases hzu' with hzu' | hzu'
  · rcases hzv' with hzv' | hzv'
    · exact Or.inl (witness_eq_of_lower hS hu hv (hzu'.symm.trans hzv'))
    · rcases hzw' with hzw' | hzw'
      · exact Or.inr (Or.inl (witness_eq_of_lower hS hu hw (hzu'.symm.trans hzw')))
      · exact Or.inr (Or.inr (witness_eq_of_upper hS hx hv hw hzv' hzw'))
  · rcases hzv' with hzv' | hzv'
    · rcases hzw' with hzw' | hzw'
      · exact Or.inr (Or.inr (witness_eq_of_lower hS hv hw (hzv'.symm.trans hzw')))
      · exact Or.inr (Or.inl (witness_eq_of_upper hS hx hu hw hzu' hzw'))
    · exact Or.inl (witness_eq_of_upper hS hx hu hv hzu' hzv')

theorem witness_degree_two {A : Nat → Prop} {x : Nat}
    (hS : IsSidon A) (hx : Above A x) (W : List WitnessTriple) (hn : W.Nodup)
    (hsound : ∀ w, w ∈ W → Witness A x w.1 w.2.1 w.2.2) :
    ∀ d, (W.filter (witnessSupport d)).length ≤ 2 := by
  apply FiniteCover.degree_two_of_no_three witnessSupport W hn
  intro d u hu hdu v hv hdv w hw hdw
  exact three_witnesses_same_vertex hS hx (hsound u hu) (hsound v hv)
    (hsound w hw) hdu hdv hdw

/-- Covers are exactly admissible deletions, for a complete witness list. -/
theorem witness_cover_iff_admissible {A : Nat → Prop} {x : Nat}
    (hS : IsSidon A) (hx : Above A x) (W : List WitnessTriple)
    (henum : ∀ w, w ∈ W ↔ Witness A x w.1 w.2.1 w.2.2) (D : List Nat) :
    FiniteCover.Covers witnessSupport D W ↔
      IsSidon (Insert (Delete A (fun d => d ∈ D)) x) := by
  rw [delete_insert_iff_hits hS hx]
  constructor
  · intro hc a b c hw
    have hmem : (a, b, c) ∈ W := (henum (a, b, c)).mpr hw
    obtain ⟨d, hd, hs⟩ := hc (a, b, c) hmem
    rcases (witnessSupport_iff d (a, b, c)).mp hs with he | he | he
    · exact Or.inl (by simpa only [he] using hd)
    · exact Or.inr (Or.inl (by simpa only [he] using hd))
    · exact Or.inr (Or.inr (by simpa only [he] using hd))
  · intro h w hw
    have hh := h w.1 w.2.1 w.2.2 ((henum w).mp hw)
    rcases hh with ha | hb | hc
    · exact ⟨w.1, ha, (witnessSupport_iff _ _).mpr (Or.inl rfl)⟩
    · exact ⟨w.2.1, hb, (witnessSupport_iff _ _).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨w.2.2, hc, (witnessSupport_iff _ _).mpr (Or.inr (Or.inr rfl))⟩

/-- Exact attained deletion optimum for a complete duplicate-free witness list. -/
theorem minimum_deletion_eq_witnesses_sub_maximum_matching
    {A : Nat → Prop} {x : Nat} (hS : IsSidon A) (hx : Above A x)
    (W : List WitnessTriple) (hn : W.Nodup)
    (henum : ∀ w, w ∈ W ↔ Witness A x w.1 w.2.1 w.2.2) :
    ∃ (k : Nat) (D : List Nat),
      FiniteCover.Matching (FiniteCover.Overlap witnessSupport) W k ∧
      (∀ j, FiniteCover.Matching (FiniteCover.Overlap witnessSupport) W j → j ≤ k) ∧
      IsSidon (Insert (Delete A (fun d => d ∈ D)) x) ∧
      D.length = W.length - k ∧
      (∀ E : List Nat, IsSidon (Insert (Delete A (fun d => d ∈ E)) x) →
        D.length ≤ E.length) := by
  have hne : ∀ w, w ∈ W → ∃ d, witnessSupport d w = true := by
    intro w _
    exact ⟨w.1, (witnessSupport_iff _ _).mpr (Or.inl rfl)⟩
  obtain ⟨k, D, hm, hmax, hc, he, hmin⟩ :=
    FiniteCover.minimum_cover_eq_vertices_sub_maximum_matching witnessSupport W hne
      (witness_degree_two hS hx W hn (fun w hw => (henum w).mp hw))
  refine ⟨k, D, hm, hmax, (witness_cover_iff_admissible hS hx W henum D).mp hc,
    he, ?_⟩
  intro E hE
  exact hmin E ((witness_cover_iff_admissible hS hx W henum E).mpr hE)

private def normalizedDeletion (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | a :: D =>
      if p a = true ∧ a ∉ D then a :: normalizedDeletion p D
      else normalizedDeletion p D

private theorem mem_normalizedDeletion (p : Nat → Bool) (d : Nat) (D : List Nat) :
    d ∈ normalizedDeletion p D ↔ p d = true ∧ d ∈ D := by
  induction D with
  | nil => simp [normalizedDeletion]
  | cons a D ih =>
      by_cases he : d = a
      · subst d
        by_cases hp : p a = true
        · by_cases ha : a ∈ D
          · simp [normalizedDeletion, hp, ha, ih]
          · simp [normalizedDeletion, hp, ha]
        · simp [normalizedDeletion, hp, ih]
      · by_cases hk : p a = true ∧ a ∉ D
        · simp [normalizedDeletion, hk, ih, he]
        · simp [normalizedDeletion, hk, ih, he]

private theorem normalizedDeletion_nodup (p : Nat → Bool) (D : List Nat) :
    (normalizedDeletion p D).Nodup := by
  induction D with
  | nil => simp [normalizedDeletion]
  | cons a D ih =>
      by_cases hk : p a = true ∧ a ∉ D
      · simp only [normalizedDeletion, ite_eq_left hk, List.nodup_cons]
        refine ⟨?_, ih⟩
        intro ha
        exact hk.2 ((mem_normalizedDeletion p a D).mp ha).2
      · simpa only [normalizedDeletion, ite_eq_right hk] using ih

private theorem normalizedDeletion_length_le (p : Nat → Bool) (D : List Nat) :
    (normalizedDeletion p D).length ≤ D.length := by
  induction D with
  | nil => simp [normalizedDeletion]
  | cons a D ih =>
      by_cases hk : p a = true ∧ a ∉ D
      · simp only [normalizedDeletion, ite_eq_left hk, List.length_cons]
        omega
      · simp only [normalizedDeletion, ite_eq_right hk, List.length_cons]
        omega

/-- The optimizer contains only distinct old elements, so its length is
the number of elements actually deleted. -/
theorem minimum_deletion_set_eq_witnesses_sub_maximum_matching
    {A : Nat → Prop} {x : Nat} (hS : IsSidon A) (hx : Above A x)
    (W : List WitnessTriple) (hn : W.Nodup)
    (henum : ∀ w, w ∈ W ↔ Witness A x w.1 w.2.1 w.2.2) :
    ∃ (k : Nat) (D : List Nat),
      FiniteCover.Matching (FiniteCover.Overlap witnessSupport) W k ∧
      (∀ j, FiniteCover.Matching (FiniteCover.Overlap witnessSupport) W j → j ≤ k) ∧
      D.Nodup ∧ (∀ d, d ∈ D → A d) ∧
      IsSidon (Insert (Delete A (fun d => d ∈ D)) x) ∧
      D.length = W.length - k ∧
      (∀ E : List Nat, IsSidon (Insert (Delete A (fun d => d ∈ E)) x) →
        D.length ≤ E.length) := by
  classical
  obtain ⟨k, D, hm, hmax, hAd, he, hmin⟩ :=
    minimum_deletion_eq_witnesses_sub_maximum_matching hS hx W hn henum
  let E := normalizedDeletion (fun d => decide (A d)) D
  have hmem : ∀ d, d ∈ E ↔ A d ∧ d ∈ D := by
    intro d
    simpa only [decide_eq_true_eq] using
      (mem_normalizedDeletion (fun d => decide (A d)) d D)
  have hdel : Delete A (fun d => d ∈ E) = Delete A (fun d => d ∈ D) := by
    funext d
    apply propext
    change (A d ∧ ¬ d ∈ E) ↔ (A d ∧ ¬ d ∈ D)
    rw [hmem d]
    constructor
    · intro h
      exact ⟨h.1, fun hd => h.2 ⟨h.1, hd⟩⟩
    · intro h
      exact ⟨h.1, fun hd => h.2 hd.2⟩
  have hAdE : IsSidon (Insert (Delete A (fun d => d ∈ E)) x) := by
    rw [hdel]
    exact hAd
  have hEq : E.length = D.length :=
    Nat.le_antisymm (normalizedDeletion_length_le _ _) (hmin E hAdE)
  refine ⟨k, E, hm, hmax, normalizedDeletion_nodup _ _, ?_, hAdE,
    hEq.trans he, ?_⟩
  · intro d hd
    exact ((hmem d).mp hd).1
  · intro F hF
    rw [hEq]
    exact hmin F hF

/-- A sound list of distinct witnesses certifies a deletion lower bound
without enumerating every witness. -/
theorem witness_count_le_twice_deletions
    {A : Nat → Prop} {x : Nat} (hS : IsSidon A) (hx : Above A x)
    (W : List WitnessTriple) (hn : W.Nodup)
    (hsound : ∀ w, w ∈ W → Witness A x w.1 w.2.1 w.2.2)
    (D : List Nat) (had : IsSidon (Insert (Delete A (fun d => d ∈ D)) x)) :
    W.length ≤ 2 * D.length := by
  have hhit := (delete_insert_iff_hits hS hx).mp had
  have hc : FiniteCover.Covers witnessSupport D W := by
    intro w hw
    rcases hhit w.1 w.2.1 w.2.2 (hsound w hw) with ha | hb | hc
    · exact ⟨w.1, ha, (witnessSupport_iff _ _).mpr (Or.inl rfl)⟩
    · exact ⟨w.2.1, hb, (witnessSupport_iff _ _).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨w.2.2, hc, (witnessSupport_iff _ _).mpr (Or.inr (Or.inr rfl))⟩
  obtain ⟨j, hj, hlen⟩ := FiniteCover.matching_of_cover witnessSupport D W hc
    (fun d _ => witness_degree_two hS hx W hn hsound d)
  have := FiniteCover.matching_bound hj
  omega

theorem resistant_of_many_witnesses
    {A : Nat → Prop} {x : Nat} (hS : IsSidon A) (hx : Above A x)
    (W : List WitnessTriple) (hn : W.Nodup)
    (hsound : ∀ w, w ∈ W → Witness A x w.1 w.2.1 w.2.2)
    (D : List Nat) (hlarge : 2 * D.length < W.length) :
    ¬ IsSidon (Insert (Delete A (fun d => d ∈ D)) x) := by
  intro had
  have := witness_count_le_twice_deletions hS hx W hn hsound D had
  omega

end Sidon340

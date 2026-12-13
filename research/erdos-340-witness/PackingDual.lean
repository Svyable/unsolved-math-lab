import Forest
import Enumeration

set_option autoImplicit false

namespace Sidon340.PackingDual

/-- A packing is a duplicate-free family of pairwise disjoint witness supports. -/
def Packing (P : List WitnessTriple) : Prop :=
  P.Nodup ∧ ∀ u, u ∈ P → ∀ v, v ∈ P → u ≠ v →
    ¬ FiniteCover.Overlap witnessSupport u v

def LowerCover (P : List WitnessTriple) : List Nat := P.map (fun w => w.1)

private theorem overlap_symm {u v : WitnessTriple}
    (h : FiniteCover.Overlap witnessSupport u v) :
    FiniteCover.Overlap witnessSupport v u := by
  obtain ⟨z, hu, hv⟩ := h
  exact ⟨z, hv, hu⟩

private theorem max_lower (W : List WitnessTriple) (hne : W ≠ []) :
    ∃ v, v ∈ W ∧ ∀ w, w ∈ W → w.1 ≤ v.1 := by
  induction W with
  | nil => exact False.elim (hne rfl)
  | cons a W ih =>
    by_cases he : W = []
    · subst W
      refine ⟨a, by simp, ?_⟩
      intro w hw
      have h : w = a := by simpa using hw
      subst w
      exact Nat.le_refl _
    · obtain ⟨v, hv, hmax⟩ := ih he
      rcases Nat.le_total a.1 v.1 with hl | hl
      · refine ⟨v, by simp [hv], ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hl
        · exact hmax w hw
      · refine ⟨a, by simp, ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax w hw) hl

/-- A maximum-lower-endpoint witness has all of its neighbors hit by its
own lower endpoint. This is stronger than an abstract leaf existence lemma. -/
theorem largest_lower_hits_every_overlap {A : Nat → Prop} {x : Nat}
    (hS : IsSidon A) (hx : Above A x) {u v : WitnessTriple}
    (hu : Witness A x u.1 u.2.1 u.2.2)
    (hv : Witness A x v.1 v.2.1 v.2.2) (hle : u.1 ≤ v.1)
    (h : FiniteCover.Overlap witnessSupport u v) :
    witnessSupport v.1 u = true := by
  by_cases he : u = v
  · subst u
    exact (witnessSupport_iff _ _).mpr (Or.inl rfl)
  · have ha : Adjacent u v := (adjacent_iff_overlap u v).2 ⟨he,h⟩
    exact (witnessSupport_iff _ _).mpr
      (Or.inr (adjacent_lower_is_upper hS hx hu hv hle ha))

/-- Deleting only lower endpoints of disjoint witnesses suffices to hit
the entire list. Pick the largest lower endpoint, discard its neighborhood,
and descend in list length. -/
private theorem pack_aux {A : Nat → Prop} {x : Nat}
    (hS : IsSidon A) (hx : Above A x) (n : Nat) :
    ∀ W : List WitnessTriple, W.Nodup →
      (∀ w, w ∈ W → Witness A x w.1 w.2.1 w.2.2) →
      W.length ≤ n →
      ∃ P : List WitnessTriple, Packing P ∧
        (∀ w, w ∈ P → w ∈ W) ∧
        FiniteCover.Covers witnessSupport (LowerCover P) W := by
  induction n with
  | zero =>
    intro W _ _ hlen
    have he : W = [] := List.length_eq_zero_iff.mp (by omega)
    subst W
    exact ⟨[], by simp [Packing], by simp, by simp [FiniteCover.Covers]⟩
  | succ n ih =>
    intro W hn hs hlen
    by_cases he : W = []
    · subst W
      exact ⟨[], by simp [Packing], by simp, by simp [FiniteCover.Covers]⟩
    obtain ⟨v,hv,hmax⟩ := max_lower W he
    let V := W.filter (fun w => !(witnessSupport v.1 w))
    have hvhit : witnessSupport v.1 v = true :=
      (witnessSupport_iff _ _).mpr (Or.inl rfl)
    have hvf : v ∈ W.filter (witnessSupport v.1) := List.mem_filter.mpr ⟨hv,hvhit⟩
    have hpos : 0 < (W.filter (witnessSupport v.1)).length := by
      cases hf : W.filter (witnessSupport v.1) with
      | nil => simp [hf] at hvf
      | cons w ws => simp
    have hp := List.filter_append_perm (witnessSupport v.1) W
    have hlen' : (W.filter (witnessSupport v.1)).length + V.length = W.length := by
      simpa only [List.length_append] using hp.length_eq
    have hVlen : V.length ≤ n := by omega
    have hVn : V.Nodup := List.Nodup.sublist List.filter_sublist hn
    have hsub : ∀ w, w ∈ V → w ∈ W := fun w hw => (List.mem_filter.mp hw).1
    obtain ⟨P,hP,hPW,hC⟩ := ih V hVn (fun w hw => hs w (hsub w hw)) hVlen
    have hno : ∀ w, w ∈ P → ¬ FiniteCover.Overlap witnessSupport v w := by
      intro w hw ho
      have hwV := hPW w hw
      have hwW := hsub w hwV
      have ht := largest_lower_hits_every_overlap hS hx (hs w hwW) (hs v hv)
        (hmax w hwW) (overlap_symm ho)
      have hf := (List.mem_filter.mp hwV).2
      simp [ht] at hf
    have hvP : v ∉ P := by
      intro h
      exact hno v h ⟨v.1,hvhit,hvhit⟩
    refine ⟨v :: P, ⟨List.nodup_cons.mpr ⟨hvP,hP.1⟩, ?_⟩, ?_, ?_⟩
    · intro u hu w hw hne
      rcases List.mem_cons.mp hu with he | hu'
      · rcases List.mem_cons.mp hw with he' | hw'
        · exact False.elim (hne (he.trans he'.symm))
        · intro ho
          rw [he] at ho
          exact hno w hw' ho
      · rcases List.mem_cons.mp hw with he | hw'
        · intro ho
          rw [he] at ho
          exact hno u hu' (overlap_symm ho)
        · exact hP.2 u hu' w hw' hne
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv
      · exact hsub w (hPW w hw)
    · intro w hw
      cases hh : witnessSupport v.1 w with
      | true => exact ⟨v.1, by simp [LowerCover], hh⟩
      | false =>
        have hwV : w ∈ V := by simp [V,hw,hh]
        obtain ⟨d,hd,hhit⟩ := hC w hwV
        exact ⟨d, by simpa only [LowerCover,List.map_cons,List.mem_cons] using
          (Or.inr hd : d = v.1 ∨ d ∈ LowerCover P), hhit⟩

theorem packing_cover {A : Nat → Prop} {x : Nat}
    (hS : IsSidon A) (hx : Above A x)
    (W : List WitnessTriple) (hn : W.Nodup)
    (hs : ∀ w, w ∈ W → Witness A x w.1 w.2.1 w.2.2) :
    ∃ P : List WitnessTriple, Packing P ∧ (∀ w, w ∈ P → w ∈ W) ∧
      FiniteCover.Covers witnessSupport (LowerCover P) W :=
  pack_aux hS hx W.length W hn hs (Nat.le_refl _)

private theorem hit_at_most_one (P : List WitnessTriple) (hP : Packing P) (d : Nat) :
    (P.filter (witnessSupport d)).length ≤ 1 := by
  let Q := P.filter (witnessSupport d)
  have hn : Q.Nodup := List.Nodup.sublist List.filter_sublist hP.1
  have he : ∀ u, u ∈ Q → ∀ v, v ∈ Q → u = v := by
    intro u hu v hv
    have hu' := List.mem_filter.mp hu
    have hv' := List.mem_filter.mp hv
    by_cases h : u = v
    · exact h
    · exact False.elim (hP.2 u hu'.1 v hv'.1 h ⟨d,hu'.2,hv'.2⟩)
  change Q.length ≤ 1
  cases hQ : Q with
  | nil => simp
  | cons a T =>
    cases T with
    | nil => simp
    | cons b U =>
      have hab := he a (by simp [hQ]) b (by simp [hQ])
      have hn' : (a :: b :: U).Nodup := hQ ▸ hn
      exact False.elim ((List.nodup_cons.mp hn').1 (by simp [hab]))

/-- Weak duality for any family of disjoint supports and any covering list. -/
theorem packing_le_cover (D : List Nat) :
    ∀ P : List WitnessTriple, Packing P →
      FiniteCover.Covers witnessSupport D P → P.length ≤ D.length := by
  induction D with
  | nil =>
    intro P _ hc
    cases P with
    | nil => simp
    | cons a P =>
      obtain ⟨d,hd,_⟩ := hc a (by simp)
      simp at hd
  | cons d D ih =>
    intro P hP hc
    let V := P.filter (fun w => !(witnessSupport d w))
    have hV : Packing V := by
      refine ⟨List.Nodup.sublist List.filter_sublist hP.1, ?_⟩
      intro u hu v hv hne
      exact hP.2 u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1 hne
    have hcV : FiniteCover.Covers witnessSupport D V := by
      intro w hw
      have hw' := List.mem_filter.mp hw
      obtain ⟨e,he,hh⟩ := hc w hw'.1
      rcases List.mem_cons.mp he with rfl | he
      · simp [hh] at hw'
      · exact ⟨e,he,hh⟩
    have hb := ih V hV hcV
    have h1 := hit_at_most_one P hP d
    have hp := List.filter_append_perm (witnessSupport d) P
    have hlen : (P.filter (witnessSupport d)).length + V.length = P.length := by
      simpa only [List.length_append] using hp.length_eq
    simp only [List.length_cons]
    omega

/-- The packing number is exactly the repair number. An optimal repair is
obtained by deleting the lower endpoint of every witness in the packing. -/
theorem exact_packing_duality {A : Nat → Prop} {x : Nat}
    (hS : IsSidon A) (hx : Above A x) :
    ∃ P : List WitnessTriple, Packing P ∧
      (∀ w, w ∈ P → Witness A x w.1 w.2.1 w.2.2) ∧
      IsSidon (Insert (Delete A (fun d => d ∈ LowerCover P)) x) ∧
      (∀ D : List Nat, IsSidon (Insert (Delete A (fun d => d ∈ D)) x) →
        P.length ≤ D.length) ∧
      (∀ Q : List WitnessTriple, Packing Q →
        (∀ w, w ∈ Q → Witness A x w.1 w.2.1 w.2.2) →
        Q.length ≤ P.length) := by
  let W := rejectionWitnesses A x
  have henum : ∀ w, w ∈ W ↔ Witness A x w.1 w.2.1 w.2.2 := mem_rejectionWitnesses hx
  obtain ⟨P,hP,hsub,hC⟩ := packing_cover hS hx W (rejectionWitnesses_nodup A x)
    (fun w hw => (henum w).mp hw)
  have hRepair := (witness_cover_iff_admissible hS hx W henum (LowerCover P)).mp hC
  refine ⟨P,hP,(fun w hw => (henum w).mp (hsub w hw)),hRepair,?_,?_⟩
  · intro D hD
    have hCD := (witness_cover_iff_admissible hS hx W henum D).mpr hD
    exact packing_le_cover D P hP (fun w hw => hCD w (hsub w hw))
  · intro Q hQ hsound
    have hCQ : FiniteCover.Covers witnessSupport (LowerCover P) Q :=
      fun w hw => hC w ((henum w).mpr (hsound w hw))
    have hb := packing_le_cover (LowerCover P) Q hQ hCQ
    simpa only [LowerCover,List.length_map] using hb

end Sidon340.PackingDual

import SidonMatching

set_option autoImplicit false

namespace Sidon340

def Touches (z : Nat) (w : WitnessTriple) : Prop :=
  z = w.1 ∨ z = w.2.1 ∨ z = w.2.2

def Adjacent (u v : WitnessTriple) : Prop :=
  u ≠ v ∧ ∃ z, Touches z u ∧ Touches z v

/-- The forest and matching statements use the same graph, excluding self edges. -/
theorem adjacent_iff_overlap (u v : WitnessTriple) :
    Adjacent u v ↔ u ≠ v ∧ FiniteCover.Overlap witnessSupport u v := by
  constructor
  · intro h
    obtain ⟨hne, z, hu, hv⟩ := h
    exact ⟨hne, z, (witnessSupport_iff z u).mpr hu, (witnessSupport_iff z v).mpr hv⟩
  · intro h
    obtain ⟨hne, z, hu, hv⟩ := h
    exact ⟨hne, z, (witnessSupport_iff z u).mp hu, (witnessSupport_iff z v).mp hv⟩

theorem adjacent_symm {u v : WitnessTriple} (h : Adjacent u v) : Adjacent v u := by
  obtain ⟨hne, z, hu, hv⟩ := h
  exact ⟨fun he => hne he.symm, z, hv, hu⟩

/-- An edge points from an upper role to a strictly larger lower role. -/
theorem adjacent_lower_is_upper {A : Nat → Prop} {x : Nat} {u v : WitnessTriple}
    (hS : IsSidon A) (hx : Above A x)
    (hu : Witness A x u.1 u.2.1 u.2.2)
    (hv : Witness A x v.1 v.2.1 v.2.2)
    (hle : u.1 ≤ v.1) (hadj : Adjacent u v) :
    v.1 = u.2.1 ∨ v.1 = u.2.2 := by
  have hvlt := witness_lt hx hv
  obtain ⟨hne, z, hzu, hzv⟩ := hadj
  rcases hzu with hzu | hzu
  · rcases hzv with hzv | hzv
    · exact False.elim (hne (witness_eq_of_lower hS hu hv (hzu.symm.trans hzv)))
    · rcases hzv with hzv | hzv <;> omega
  · rcases hzv with hzv | hzv
    · rcases hzu with hzu | hzu
      · exact Or.inl (hzv.symm.trans hzu)
      · exact Or.inr (hzv.symm.trans hzu)
    · exact False.elim (hne (witness_eq_of_upper hS hx hu hv hzu hzv))

theorem lower_neighbors_unique {A : Nat → Prop} {x : Nat} {u v w : WitnessTriple}
    (hS : IsSidon A) (hx : Above A x)
    (hu : Witness A x u.1 u.2.1 u.2.2)
    (hv : Witness A x v.1 v.2.1 v.2.2)
    (hw : Witness A x w.1 w.2.1 w.2.2)
    (huv : u.1 ≤ v.1) (hwv : w.1 ≤ v.1)
    (ha : Adjacent u v) (hb : Adjacent w v) : u = w := by
  exact witness_eq_of_upper hS hx hu hw
    (adjacent_lower_is_upper hS hx hu hv huv ha)
    (adjacent_lower_is_upper hS hx hw hv hwv hb)

private theorem max_index (r : Nat → Nat) :
    ∀ n, 0 < n → ∃ i, i < n ∧ ∀ j, j < n → r j ≤ r i := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro _
    by_cases hn : n = 0
    · subst n
      refine ⟨0, by omega, ?_⟩
      intro j hj
      have hj0 : j = 0 := by omega
      subst j
      exact Nat.le_refl _
    · obtain ⟨i, hi, hmax⟩ := ih (by omega)
      by_cases hr : r n ≤ r i
      · refine ⟨i, by omega, ?_⟩
        intro j hj
        by_cases hjn : j = n
        · subst j; exact hr
        · exact hmax j (by omega)
      · refine ⟨n, by omega, ?_⟩
        intro j hj
        by_cases hjn : j = n
        · subst j; exact Nat.le_refl _
        · have hjmax := hmax j (by omega)
          omega

/-- Every proposed simple cycle in the arithmetic witness overlap graph fails. -/
theorem no_witness_cycle {A : Nat → Prop} {x : Nat}
    (hS : IsSidon A) (hx : Above A x)
    (n : Nat) (hn : 3 ≤ n) (w : Nat → WitnessTriple)
    (hvalid : ∀ i, i < n → Witness A x (w i).1 (w i).2.1 (w i).2.2)
    (hinj : ∀ i, i < n → ∀ j, j < n → w i = w j → i = j)
    (hedge : ∀ i, i + 1 < n → Adjacent (w i) (w (i + 1)))
    (hclose : Adjacent (w (n - 1)) (w 0)) : False := by
  obtain ⟨i, hi, hmax⟩ := max_index (fun j => (w j).1) n (by omega)
  have hvi := hvalid i hi
  by_cases hi0 : i = 0
  · subst i
    have h1 : 1 < n := by omega
    have hl : n - 1 < n := by omega
    have ha : Adjacent (w 1) (w 0) := adjacent_symm (hedge 0 (by omega))
    have heq := lower_neighbors_unique hS hx (hvalid 1 h1) hvi (hvalid (n - 1) hl)
      (hmax 1 h1) (hmax (n - 1) hl) ha hclose
    have hei := hinj 1 h1 (n - 1) hl heq
    omega
  · by_cases hil : i + 1 = n
    · have hp : i - 1 < n := by omega
      have h0 : 0 < n := by omega
      have hip : (i - 1) + 1 = i := by omega
      have ha : Adjacent (w (i - 1)) (w i) := by
        have h := hedge (i - 1) (by omega)
        simpa only [hip] using h
      have hib : n - 1 = i := by omega
      have hb : Adjacent (w 0) (w i) := by
        have h := adjacent_symm hclose
        simpa only [hib] using h
      have heq := lower_neighbors_unique hS hx (hvalid (i - 1) hp) hvi (hvalid 0 h0)
        (hmax (i - 1) hp) (hmax 0 h0) ha hb
      have hei := hinj (i - 1) hp 0 h0 heq
      omega
    · have hp : i - 1 < n := by omega
      have hnxt : i + 1 < n := by omega
      have hip : (i - 1) + 1 = i := by omega
      have ha : Adjacent (w (i - 1)) (w i) := by
        have h := hedge (i - 1) (by omega)
        simpa only [hip] using h
      have hb := adjacent_symm (hedge i hnxt)
      have heq := lower_neighbors_unique hS hx (hvalid (i - 1) hp) hvi
        (hvalid (i + 1) hnxt) (hmax (i - 1) hp) (hmax (i + 1) hnxt) ha hb
      have hei := hinj (i - 1) hp (i + 1) hnxt heq
      omega

end Sidon340

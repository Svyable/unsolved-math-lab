import HoleRoleBridge

set_option warningAsError true

namespace SidonRoleCut

/-- Folding signed lags to positive lags can identify only a reflected pair. -/
theorem lag_collision {x a b : Int}
    (he : (x-a).natAbs=(x-b).natAbs) :
    a=b ∨ a+b=2*x := by
  rcases Int.natAbs_eq_natAbs_iff.mp he with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Missing signed lags stay missing after folding. -/
theorem positive_lag_missing {A : Int → Prop} {x a : Int}
    (ha : A a) (hx : ¬ A x) (hd : ¬ Diff A (x-a)) :
    0 < (x-a).natAbs ∧ ¬ Diff A (Int.ofNat (x-a).natAbs) := by
  refine ⟨Int.natAbs_pos.mpr ?_,?_⟩
  · intro h
    have he : x=a := by omega
    exact hx (he.symm ▸ ha)
  · intro h
    have he := Int.natAbs_eq_iff.mp (rfl : (x-a).natAbs=(x-a).natAbs)
    rcases he with hp | hm
    · exact hd (hp.symm ▸ h)
    · exact hd (hm.symm ▸ (diff_neg_iff.mpr h))

private theorem nodup_map_of_inj {α β : Type} (f : α → β) (L : List α)
    (hn : L.Nodup)
    (hi : ∀ a ∈ L, ∀ b ∈ L, f a=f b → a=b) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    refine ⟨?_,?_⟩
    · intro h
      obtain ⟨b,hb,he⟩ := List.mem_map.mp h
      have hba := hi b (List.mem_cons_of_mem _ hb) a (by simp) he
      exact ha (hba ▸ hb)
    · exact ih ht (fun b hb c hc he => hi b (List.mem_cons_of_mem _ hb)
        c (List.mem_cons_of_mem _ hc) he)

/-- Exact one-reflection pruning: either the entire anchor list has
distinct positive lags, or removing one actual anchor makes them distinct.
No completeness or density assumptions enter. -/
theorem lag_prune {A : Int → Prop} {x : Int}
    (hs : Sidon A) (L : List Int) (hn : L.Nodup) (hA : ∀ a ∈ L, A a) :
    (L.map (fun a => (x-a).natAbs)).Nodup ∨
    ∃ a ∈ L, ((L.erase a).map (fun z => (x-z).natAbs)).Nodup := by
  classical
  by_cases h : ∃ a ∈ L, ∃ b ∈ L, a≠b ∧ a+b=2*x
  · obtain ⟨a,ha,b,hb,hab,he⟩ := h
    right
    refine ⟨a,ha,nodup_map_of_inj _ _ (hn.erase a) ?_⟩
    intro c hc d hd hcd
    rcases lag_collision hcd with heq | hsum
    · exact heq
    · have hcL := List.mem_of_mem_erase hc
      have hdL := List.mem_of_mem_erase hd
      have hu := reflected_unique hs (hA a ha) (hA b hb) (hA c hcL) (hA d hdL) he hsum
      rcases hu with h | h
      · exact False.elim (hn.not_mem_erase (h.1.symm ▸ hc))
      · exact False.elim (hn.not_mem_erase (h.1.symm ▸ hd))
  · left
    apply nodup_map_of_inj _ _ hn
    intro a ha b hb he
    rcases lag_collision he with heq | heq
    · exact heq
    · by_cases he' : a=b
      · exact he'
      · exact False.elim (h ⟨a,ha,b,hb,he',heq⟩)

def Mass {α : Type} (w : α → Nat) (L : List α) : Nat := (L.map w).sum

private theorem mass_erase {α : Type} [DecidableEq α] (w : α → Nat)
    (L : List α) {a : α} (ha : a ∈ L) :
    Mass w L = w a + Mass w (L.erase a) := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    by_cases he : b=a
    · subst b
      simp [Mass,List.erase_cons_head]
    · have ht : a ∈ L := by
        rcases List.mem_cons.mp ha with h | h
        · exact False.elim (he h.symm)
        · exact h
      have hbeq : ¬ (b == a) = true := by simpa using he
      rw [List.erase_cons_tail hbeq]
      have hi := ih ht
      change w b + Mass w L = w a + (w b + Mass w (L.erase a))
      omega

private theorem mass_subset_le {α : Type} [DecidableEq α] (w : α → Nat)
    (L U : List α) (hn : L.Nodup)
    (hsub : ∀ a ∈ L, a ∈ U) : Mass w L ≤ Mass w U := by
  induction L generalizing U with
  | nil => simp [Mass]
  | cons a L ih =>
    obtain ⟨ha,hnL⟩ := List.nodup_cons.mp hn
    have haU := hsub a (by simp)
    have ht : ∀ b ∈ L, b ∈ U.erase a := by
      intro b hb
      have hne : b≠a := by
        intro he
        exact ha (he ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hsub b (List.mem_cons_of_mem _ hb))
    have h := ih (U.erase a) hnL ht
    have he := mass_erase w U haU
    change w a + Mass w L ≤ Mass w U
    omega

private theorem lag_mass_map (w : Nat → Nat) (x : Int) (L : List Int) :
    Mass w (L.map (fun a => (x-a).natAbs)) =
    Mass (fun a => w ((x-a).natAbs)) L := by
  simp [Mass,List.map_map,Function.comp_def]

/-- Same-set, same-hole-window transfer to the positive missing-difference
budget. U is any finite list of the actual positive holes in the window;
weights are arbitrary nonnegative common-scale units. The only possible
loss from signed-to-positive folding is one weight, bounded by M. -/
theorem protected_mass_le_hole_mass {A : Int → Prop} {x : Int}
    (hs : Sidon A) (L : List Int) (U : List Nat) (w : Nat → Nat) (M : Nat)
    (hn : L.Nodup) (hp : ∀ a ∈ L, Protected A x a)
    (hU : ∀ a ∈ L, (x-a).natAbs ∈ U)
    (hcap : ∀ d ∈ U, w d ≤ M) :
    Mass (fun a => w ((x-a).natAbs)) L ≤ Mass w U + M := by
  have hA : ∀ a ∈ L, A a := fun a ha => (hp a ha).1
  rcases lag_prune hs L hn hA with hgood | ⟨a,ha,hgood⟩
  · have hsub : ∀ d ∈ L.map (fun a => (x-a).natAbs), d ∈ U := by
      intro d hd
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hd
      exact he ▸ hU a ha
    have hb := mass_subset_le w _ U hgood hsub
    rw [lag_mass_map] at hb
    omega
  · have hsub : ∀ d ∈ (L.erase a).map (fun z => (x-z).natAbs), d ∈ U := by
      intro d hd
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hd
      exact he ▸ hU b (List.mem_of_mem_erase hb)
    have hb := mass_subset_le w _ U hgood hsub
    rw [lag_mass_map] at hb
    have he := mass_erase (fun z => w ((x-z).natAbs)) L ha
    have hc := hcap _ (hU a ha)
    omega

/-- No reflected pair implies the exact inequality with no correction. -/
theorem protected_mass_no_reflection {A : Int → Prop} {x : Int}
    (L : List Int) (U : List Nat) (w : Nat → Nat)
    (hn : L.Nodup) (hp : ∀ a ∈ L, Protected A x a)
    (hU : ∀ a ∈ L, (x-a).natAbs ∈ U)
    (hR : ∀ a b, A a → A b → a+b≠2*x) :
    Mass (fun a => w ((x-a).natAbs)) L ≤ Mass w U := by
  have hi : ∀ a ∈ L, ∀ b ∈ L, (x-a).natAbs=(x-b).natAbs → a=b := by
    intro a ha b hb h
    rcases lag_collision h with he | he
    · exact he
    · exact False.elim (hR a b (hp a ha).1 (hp b hb).1 he)
  have hgood := nodup_map_of_inj (fun a => (x-a).natAbs) L hn hi
  have hsub : ∀ d ∈ L.map (fun a => (x-a).natAbs), d ∈ U := by
    intro d hd
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hd
    exact he ▸ hU a ha
  have h := mass_subset_le w _ U hgood hsub
  rwa [lag_mass_map] at h

-- Actual hole-window adapter: inclusion follows from the missing-lag proof,
-- not from an assumed assignment of anchors to holes.
theorem local_defect_budget {A : Int → Prop} {x : Int}
    (hs : Sidon A) (hx : ¬ A x) (L : List Int) (U : List Nat)
    (w : Nat → Nat) (M : Nat) (window : Nat → Prop)
    (hn : L.Nodup) (hp : ∀ a ∈ L, Protected A x a)
    (hwin : ∀ a ∈ L, window (x-a).natAbs)
    (hcomplete : ∀ d : Nat, 0<d → ¬ Diff A (Int.ofNat d) → window d → d∈U)
    (hcap : ∀ d ∈ U, w d ≤ M) :
    Mass (fun a => w ((x-a).natAbs)) L ≤ Mass w U + M := by
  apply protected_mass_le_hole_mass hs L U w M hn hp _ hcap
  intro a ha
  have hh := hp a ha
  have hd := positive_lag_missing hh.1 hx hh.2.1
  exact hcomplete _ hd.1 hd.2 (hwin a ha)

/-- Sharpness on genuine protected parents: the correction cannot be omitted. -/
def foldWitness : List Int := [0,1,8,10,13]

theorem fold_witness_sidon : Sidon (fun z => z ∈ foldWitness) :=
  finite_sidon_of_index _ (by decide)

theorem fold_witness_protected :
    Protected (fun z => z ∈ foldWitness) 7 1 ∧
    Protected (fun z => z ∈ foldWitness) 7 13 := by
  constructor
  · refine ⟨by decide,?_,⟨0,8,by decide,by decide,by decide⟩⟩
    rintro ⟨u,v,hu,hv,he⟩
    have h : 6 ∈ spectrum (·-·) foldWitness :=
      mem_spectrum.mpr ⟨u,v,hu,hv,by omega⟩
    exact (by decide : 6 ∉ spectrum (·-·) foldWitness) h
  · refine ⟨by decide,?_,⟨10,10,by decide,by decide,by decide⟩⟩
    rintro ⟨u,v,hu,hv,he⟩
    have h : -6 ∈ spectrum (·-·) foldWitness :=
      mem_spectrum.mpr ⟨u,v,hu,hv,by omega⟩
    exact (by decide : -6 ∉ spectrum (·-·) foldWitness) h

theorem fold_witness_sharp :
    Mass (fun a : Int => (fun _ : Nat => 1) ((7-a).natAbs)) [1,13] = 2 ∧
    Mass (fun _ : Nat => 1) [6] = 1 ∧ (7-(1:Int)).natAbs=(7-(13:Int)).natAbs := by
  decide

#print axioms lag_collision
#print axioms positive_lag_missing
#print axioms lag_prune
#print axioms protected_mass_le_hole_mass
#print axioms protected_mass_no_reflection
#print axioms local_defect_budget
#print axioms fold_witness_sidon
#print axioms fold_witness_protected
#print axioms fold_witness_sharp


/-- The translated family has an exact global signed-lag budget off the
diagonal. A fixed lag determines an ordered difference in the original set. -/
def TranslatedLag (t : Int) (p : Int × Int) : Int := p.1+t-p.2

theorem translated_lag_inj {A : Int → Prop} (hs : Sidon A)
    (t : Int) {p q : Int × Int}
    (hp1 : A p.1) (hp2 : A p.2) (hq1 : A q.1) (hq2 : A q.2)
    (hne : p.1≠p.2) (he : TranslatedLag t p=TranslatedLag t q) : p=q := by
  have hh : p.1-p.2=q.1-q.2 := by
    unfold TranslatedLag at he
    omega
  obtain ⟨h1,h2⟩ := diff_repr_unique hs hp1 hp2 hq1 hq2 hh hne
  exact Prod.ext h1 h2

private theorem mass_partition {α : Type} (w : α → Nat)
    (P : α → Bool) (L : List α) :
    Mass w L = Mass w (L.filter P) + Mass w (L.filter (fun a => !(P a))) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases he : P a <;> simp [Mass,he] at ih ⊢ <;> omega

/-- A one-sign off-diagonal family of protected translated pairs
charges the actual positive hole budget at most once per lag. -/
theorem translated_one_sign_budget {A : Int → Prop} (hs : Sidon A)
    (t : Int) (ht : ¬ Diff A t) (R : List (Int × Int))
    (U : List Nat) (w : Nat → Nat) (window : Nat → Prop)
    (hn : R.Nodup)
    (hR : ∀ p ∈ R, A p.1 ∧ A p.2 ∧ p.1≠p.2 ∧ Protected A (p.1+t) p.2)
    (hwin : ∀ p ∈ R, window (TranslatedLag t p).natAbs)
    (hcomplete : ∀ d : Nat, 0<d → ¬ Diff A (Int.ofNat d) → window d → d∈U)
    (hsign : (∀ p ∈ R, 0≤TranslatedLag t p) ∨
             (∀ p ∈ R, TranslatedLag t p≤0)) :
    Mass (fun p => w (TranslatedLag t p).natAbs) R ≤ Mass w U := by
  have hi : ∀ p ∈ R, ∀ q ∈ R,
      (TranslatedLag t p).natAbs=(TranslatedLag t q).natAbs → p=q := by
    intro p hp q hq he
    have hp' := hR p hp
    have hq' := hR q hq
    apply translated_lag_inj hs t hp'.1 hp'.2.1 hq'.1 hq'.2.1 hp'.2.2.1
    rcases Int.natAbs_eq_natAbs_iff.mp he with h | h
    · exact h
    · rcases hsign with hpos | hneg
      · have hp0 := hpos p hp
        have hq0 := hpos q hq
        omega
      · have hp0 := hneg p hp
        have hq0 := hneg q hq
        omega
  have hgood := nodup_map_of_inj (fun p => (TranslatedLag t p).natAbs) R hn hi
  have hsub : ∀ d ∈ R.map (fun p => (TranslatedLag t p).natAbs), d ∈ U := by
    intro d hd
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hd
    have hp' := hR p hp
    have hx := hole_insert_outside hp'.1 ht
    have hm := positive_lag_missing hp'.2.1 hx hp'.2.2.2.2.1
    have hu : (TranslatedLag t p).natAbs ∈ U :=
      hcomplete _ hm.1 hm.2 (hwin p hp)
    exact he ▸ hu
  have h := mass_subset_le w _ U hgood hsub
  simpa [Mass,List.map_map,Function.comp_def] using h

/-- Aggregate defect bridge across all translated insertion points at once.
Off-diagonal signed lags have global multiplicity one, and positive lags
have multiplicity at most two. No per-insertion loss is accumulated. -/
theorem translated_offdiagonal_budget {A : Int → Prop} (hs : Sidon A)
    (t : Int) (ht : ¬ Diff A t) (R : List (Int × Int))
    (U : List Nat) (w : Nat → Nat) (window : Nat → Prop)
    (hn : R.Nodup)
    (hR : ∀ p ∈ R, A p.1 ∧ A p.2 ∧ p.1≠p.2 ∧ Protected A (p.1+t) p.2)
    (hwin : ∀ p ∈ R, window (TranslatedLag t p).natAbs)
    (hcomplete : ∀ d : Nat, 0<d → ¬ Diff A (Int.ofNat d) → window d → d∈U) :
    Mass (fun p => w (TranslatedLag t p).natAbs) R ≤ 2*Mass w U := by
  let P : Int × Int → Bool := fun p => decide (0≤TranslatedLag t p)
  let Rp := R.filter P
  let Rn := R.filter (fun p => !(P p))
  have hmemP : ∀ p ∈ Rp, p ∈ R := fun p hp => (List.mem_filter.mp hp).1
  have hmemN : ∀ p ∈ Rn, p ∈ R := fun p hp => (List.mem_filter.mp hp).1
  have hpos : ∀ p ∈ Rp, 0≤TranslatedLag t p := by
    intro p hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  have hneg : ∀ p ∈ Rn, TranslatedLag t p≤0 := by
    intro p hp
    have h := (List.mem_filter.mp hp).2
    have hn' : ¬ 0≤TranslatedLag t p := by
      intro hp'
      have he : P p = true := decide_eq_true hp'
      simp [he] at h
    omega
  have hp := translated_one_sign_budget hs t ht Rp U w window
    (List.Nodup.sublist List.filter_sublist hn)
    (fun p hp => hR p (hmemP p hp)) (fun p hp => hwin p (hmemP p hp))
    hcomplete (Or.inl hpos)
  have hm := translated_one_sign_budget hs t ht Rn U w window
    (List.Nodup.sublist List.filter_sublist hn)
    (fun p hp => hR p (hmemN p hp)) (fun p hp => hwin p (hmemN p hp))
    hcomplete (Or.inr hneg)
  have he := mass_partition (fun p => w (TranslatedLag t p).natAbs) P R
  change Mass (fun p => w (TranslatedLag t p).natAbs) R =
    Mass (fun p => w (TranslatedLag t p).natAbs) Rp +
    Mass (fun p => w (TranslatedLag t p).natAbs) Rn at he
  omega

/-- Genuine diagonal obstruction: the translated lag is shared by
three protected parents although the original set is Sidon. -/
def diagWitness : List Int := [0,1,5,8]

theorem diagonal_witness_sidon : Sidon (fun z => z ∈ diagWitness) :=
  finite_sidon_of_index _ (by decide)

theorem diagonal_witness_missing : ¬ Diff (fun z => z ∈ diagWitness) 6 := by
  intro hd
  have h : 6 ∈ spectrum (·-·) diagWitness := mem_spectrum.mpr hd
  exact (by decide : 6 ∉ spectrum (·-·) diagWitness) h

theorem diagonal_witness_protected :
    Protected (fun z => z ∈ diagWitness) 6 0 ∧
    Protected (fun z => z ∈ diagWitness) 7 1 ∧
    Protected (fun z => z ∈ diagWitness) 11 5 := by
  refine ⟨⟨by decide,?_,⟨1,5,by decide,by decide,by decide⟩⟩,
    ⟨by decide,?_,⟨0,8,by decide,by decide,by decide⟩⟩,
    ⟨by decide,?_,⟨8,8,by decide,by decide,by decide⟩⟩⟩
  all_goals
    intro hd
    obtain ⟨u,v,hu,hv,he⟩ := hd
    exact diagonal_witness_missing ⟨u,v,hu,hv,by omega⟩

theorem diagonal_witness_overload :
    Mass (fun p : Int × Int => (fun _ : Nat => 1) (TranslatedLag 6 p).natAbs)
      [(0,0),(1,1),(5,5)] = 3 ∧
    2 * Mass (fun _ : Nat => 1) [6] = 2 := by decide

#print axioms translated_lag_inj
#print axioms translated_one_sign_budget
#print axioms translated_offdiagonal_budget
#print axioms diagonal_witness_sidon
#print axioms diagonal_witness_missing
#print axioms diagonal_witness_protected
#print axioms diagonal_witness_overload

/-- The factor two in the aggregate unsigned-lag inequality is sharp:
two actual off-diagonal protected rows from different insertion points
charge the same missing positive lag with opposite signs. -/
theorem two_sign_witness_missing :
    ¬ Diff (fun z => z ∈ diagWitness) 2 := by
  intro hd
  have h : 2 ∈ spectrum (·-·) diagWitness := mem_spectrum.mpr hd
  exact (by decide : 2 ∉ spectrum (·-·) diagWitness) h

theorem two_sign_witness_protected :
    Protected (fun z => z ∈ diagWitness) 2 8 ∧
    Protected (fun z => z ∈ diagWitness) 7 1 := by
  refine ⟨⟨by decide,?_,⟨5,5,by decide,by decide,by decide⟩⟩,
    ⟨by decide,?_,⟨0,8,by decide,by decide,by decide⟩⟩⟩
  · intro h
    apply diagonal_witness_missing
    apply diff_neg_iff.mp
    obtain ⟨u,v,hu,hv,he⟩ := h
    exact ⟨u,v,hu,hv,by omega⟩
  · intro h
    obtain ⟨u,v,hu,hv,he⟩ := h
    exact diagonal_witness_missing ⟨u,v,hu,hv,by omega⟩

theorem two_sign_witness_sharp :
    TranslatedLag 2 (0,8) = -6 ∧ TranslatedLag 2 (5,1) = 6 ∧
    Mass (fun p : Int × Int => (fun _ : Nat => 1) (TranslatedLag 2 p).natAbs)
      [(0,8),(5,1)] = 2 ∧ Mass (fun _ : Nat => 1) [6] = 1 := by decide

#print axioms two_sign_witness_missing
#print axioms two_sign_witness_protected
#print axioms two_sign_witness_sharp
end SidonRoleCut

import Enumeration

set_option autoImplicit false

namespace Sidon340.Interior

/-- Freshness, not relative order, suffices for triple-witness ownership. -/
theorem fresh_upper_endpoint_unique {A : Nat → Prop} {x a a' b c c' : Nat}
    (hS : IsSidon A) (hx : ¬ A x) (hb : A b)
    (ha : A a) (ha' : A a') (hc : A c) (hc' : A c')
    (he : x + a = b + c) (he' : x + a' = b + c') :
    a = a' ∧ c = c' := by
  have hbx : b ≠ x := by
    intro h
    subst b
    exact hx hb
  have heq : c + a' = c' + a := by omega
  rcases hS c hc a' ha' c' hc' a ha heq with h | h
  · exact ⟨h.2.symm, h.1⟩
  · omega

private theorem fresh_upper_reorient {A : Nat → Prop} {x z : Nat} {w : WitnessTriple}
    (hw : Witness A x w.1 w.2.1 w.2.2) (hz : z = w.2.1 ∨ z = w.2.2) :
    ∃ c, A c ∧ x + w.1 = z + c := by
  rcases hz with hz | hz
  · exact ⟨w.2.2, hw.2.2.1, by rw [hz]; exact hw.2.2.2.2⟩
  · exact ⟨w.2.1, hw.2.1, by rw [hz]; have := hw.2.2.2.2; omega⟩

theorem fresh_witness_eq_of_upper {A : Nat → Prop} {x z : Nat} {w v : WitnessTriple}
    (hS : IsSidon A) (hx : ¬ A x)
    (hw : Witness A x w.1 w.2.1 w.2.2)
    (hv : Witness A x v.1 v.2.1 v.2.2)
    (hwz : z = w.2.1 ∨ z = w.2.2) (hvz : z = v.2.1 ∨ z = v.2.2) :
    w = v := by
  have hzA : A z := by
    rcases hwz with hz | hz
    · simpa only [hz] using hw.2.1
    · simpa only [hz] using hw.2.2.1
  obtain ⟨c, hc, he⟩ := fresh_upper_reorient hw hwz
  obtain ⟨c', hc', he'⟩ := fresh_upper_reorient hv hvz
  have hl := (fresh_upper_endpoint_unique hS hx hzA hw.1 hv.1 hc hc' he he').1
  exact witness_eq_of_lower hS hw hv hl

/-- One ground element can occur in at most two distinct witnesses. -/
theorem fresh_three_witnesses_same_vertex {A : Nat → Prop} {x z : Nat}
    {u v w : WitnessTriple} (hS : IsSidon A) (hx : ¬ A x)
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
      · exact Or.inr (Or.inr (fresh_witness_eq_of_upper hS hx hv hw hzv' hzw'))
  · rcases hzv' with hzv' | hzv'
    · rcases hzw' with hzw' | hzw'
      · exact Or.inr (Or.inr (witness_eq_of_lower hS hv hw (hzv'.symm.trans hzw')))
      · exact Or.inr (Or.inl (fresh_witness_eq_of_upper hS hx hu hw hzu' hzw'))
    · exact Or.inl (fresh_witness_eq_of_upper hS hx hu hv hzu' hzv')

theorem fresh_witness_degree_two {A : Nat → Prop} {x : Nat}
    (hS : IsSidon A) (hx : ¬ A x) (W : List WitnessTriple) (hn : W.Nodup)
    (hsound : ∀ w, w ∈ W → Witness A x w.1 w.2.1 w.2.2) :
    ∀ d, (W.filter (witnessSupport d)).length ≤ 2 := by
  apply FiniteCover.degree_two_of_no_three witnessSupport W hn
  intro d u hu hdu v hv hdv w hw hdw
  exact fresh_three_witnesses_same_vertex hS hx (hsound u hu) (hsound v hv)
    (hsound w hw) hdu hdv hdw


/-- The additional possible obstruction to an arbitrary fresh insertion. -/
def Diagonal (A : Nat → Prop) (x u v : Nat) : Prop :=
  A u ∧ A v ∧ x + x = u + v

theorem fresh_insert_iff {A : Nat → Prop} {x : Nat}
    (hS : IsSidon A) (hx : ¬ A x) :
    IsSidon (Insert A x) ↔
      (∀ a b c, Witness A x a b c → False) ∧
      (∀ b c, A b → A c → x + x ≠ b + c) := by
  have hne : ∀ a, A a → a ≠ x := by
    intro a ha he
    subst a
    exact hx ha
  constructor
  · intro h
    constructor
    · intro a b c hw
      obtain ⟨ha, hb, hc, _, heq⟩ := hw
      have hbx := hne b hb
      have hcx := hne c hc
      have he := h x (Or.inl rfl) a (Or.inr ha) b (Or.inr hb) c (Or.inr hc) heq
      rcases he with he | he <;> omega
    · intro b c hb hc heq
      have hbx := hne b hb
      have he := h x (Or.inl rfl) x (Or.inl rfl) b (Or.inr hb) c (Or.inr hc) heq
      rcases he with he | he <;> omega
  · rintro ⟨hn, hdiag⟩
    have hn' : ∀ a b c, A a → A b → A c → x + a ≠ b + c := by
      intro a b c ha hb hc he
      rcases Nat.le_total b c with h | h
      · exact hn a b c ⟨ha, hb, hc, h, he⟩
      · exact hn a c b ⟨ha, hc, hb, h, by omega⟩
    intro a ha b hb c hc d hd he
    rcases ha with rfl | ha <;> rcases hb with rfl | hb <;>
      rcases hc with rfl | hc <;> rcases hd with rfl | hd
    · exact Or.inl ⟨rfl, rfl⟩
    · have := hne d hd; omega
    · have := hne c hc; omega
    · exact False.elim (hdiag c d hc hd he)
    · have := hne b hb; omega
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨rfl, by omega⟩
    · exact False.elim (hn' b c d hb hc hd he)
    · have := hne a ha; omega
    · exact Or.inr ⟨by omega, rfl⟩
    · exact Or.inl ⟨by omega, rfl⟩
    · exact False.elim (hn' a c d ha hc hd (by omega))
    · exact False.elim (hdiag a b ha hb he.symm)
    · exact False.elim (hn' d a b hd ha hb (by omega))
    · exact False.elim (hn' c a b hc ha hb (by omega))
    · exact hS a ha b hb c hc d hd he

/-- There is at most one unordered diagonal pair; its endpoints differ. -/
theorem diagonal_unique {A : Nat → Prop} {x u v a b : Nat}
    (hS : IsSidon A) (h : Diagonal A x u v) (h' : Diagonal A x a b) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  exact hS u h.1 v h.2.1 a h'.1 b h'.2.1 (h.2.2.symm.trans h'.2.2)

theorem ordered_diagonal {A : Nat → Prop} {x : Nat}
    (hx : ¬ A x) (h : ∃ u v, Diagonal A x u v) :
    ∃ u v, Diagonal A x u v ∧ u < v := by
  obtain ⟨u, v, hu, hv, he⟩ := h
  have hne : u ≠ v := by
    intro h
    have hux : u = x := by omega
    exact hx (hux ▸ hu)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨u, v, ⟨hu, hv, he⟩, hlt⟩
  · exact ⟨v, u, ⟨hv, hu, by omega⟩, hgt⟩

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


/-- B bounds the old set, not the candidate. -/
noncomputable def allWitnesses (A : Nat → Prop) (x B : Nat) : List WitnessTriple :=
  dedupWitnesses ((triplesBelow B).filter fun w =>
    @decide (Witness A x w.1 w.2.1 w.2.2) (Classical.propDecidable _))

theorem allWitnesses_nodup (A : Nat → Prop) (x B : Nat) :
    (allWitnesses A x B).Nodup := nodup_dedupWitnesses _

theorem mem_allWitnesses {A : Nat → Prop} {x B : Nat}
    (hB : Above A B) (w : WitnessTriple) :
    w ∈ allWitnesses A x B ↔ Witness A x w.1 w.2.1 w.2.2 := by
  letI : Decidable (Witness A x w.1 w.2.1 w.2.2) := Classical.propDecidable _
  unfold allWitnesses
  rw [mem_dedupWitnesses, List.mem_filter]
  constructor
  · intro h
    exact of_decide_eq_true h.2
  · intro hw
    exact ⟨(mem_triplesBelow w B).mpr ⟨hB w.1 hw.1, hB w.2.1 hw.2.1,
      hB w.2.2 hw.2.2.1⟩, decide_eq_true hw⟩

def Repair (A : Nat → Prop) (x : Nat) (D : List Nat) : Prop :=
  IsSidon (Insert (Delete A (fun d => d ∈ D)) x)

theorem covers_iff_hits {A : Nat → Prop} {x B : Nat}
    (hB : Above A B) (D : List Nat) :
    FiniteCover.Covers witnessSupport D (allWitnesses A x B) ↔
      ∀ a b c, Witness A x a b c → Hits (fun d => d ∈ D) a b c := by
  constructor
  · intro hc a b c hw
    have hmem : (a, b, c) ∈ allWitnesses A x B := (mem_allWitnesses hB (a,b,c)).mpr hw
    obtain ⟨d, hd, hs⟩ := hc (a,b,c) hmem
    rcases (witnessSupport_iff d (a,b,c)).mp hs with he | he | he
    · exact Or.inl (by simpa only [he] using hd)
    · exact Or.inr (Or.inl (by simpa only [he] using hd))
    · exact Or.inr (Or.inr (by simpa only [he] using hd))
  · intro h w hw
    have hh := h w.1 w.2.1 w.2.2 ((mem_allWitnesses hB w).mp hw)
    rcases hh with ha | hb | hc
    · exact ⟨w.1, ha, (witnessSupport_iff _ _).mpr (Or.inl rfl)⟩
    · exact ⟨w.2.1, hb, (witnessSupport_iff _ _).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨w.2.2, hc, (witnessSupport_iff _ _).mpr (Or.inr (Or.inr rfl))⟩

theorem repair_iff {A : Nat → Prop} {x B : Nat}
    (hS : IsSidon A) (hx : ¬ A x) (hB : Above A B) (D : List Nat) :
    Repair A x D ↔ FiniteCover.Covers witnessSupport D (allWitnesses A x B) ∧
      (∀ u v, Diagonal A x u v → u ∈ D ∨ v ∈ D) := by
  have hSD : IsSidon (Delete A (fun d => d ∈ D)) :=
    isSidon_mono (fun _ hd => hd.1) hS
  have hxD : ¬ Delete A (fun d => d ∈ D) x := fun h => hx h.1
  unfold Repair
  rw [fresh_insert_iff hSD hxD, covers_iff_hits hB]
  constructor
  · rintro ⟨hT, hG⟩
    constructor
    · intro a b c hw
      by_cases ha : a ∈ D
      · exact Or.inl ha
      by_cases hb : b ∈ D
      · exact Or.inr (Or.inl hb)
      by_cases hc : c ∈ D
      · exact Or.inr (Or.inr hc)
      exact False.elim (hT a b c ⟨⟨hw.1, ha⟩, ⟨hw.2.1, hb⟩,
        ⟨hw.2.2.1, hc⟩, hw.2.2.2.1, hw.2.2.2.2⟩)
    · intro u v h
      by_cases hu : u ∈ D
      · exact Or.inl hu
      by_cases hv : v ∈ D
      · exact Or.inr hv
      exact False.elim (hG u v ⟨h.1, hu⟩ ⟨h.2.1, hv⟩ h.2.2)
  · rintro ⟨hT, hG⟩
    constructor
    · intro a b c hw
      rcases hT a b c ⟨hw.1.1, hw.2.1.1, hw.2.2.1.1,
          hw.2.2.2.1, hw.2.2.2.2⟩ with ha | hb | hc
      · exact hw.1.2 ha
      · exact hw.2.1.2 hb
      · exact hw.2.2.1.2 hc
    · intro u v hu hv he
      rcases hG u v ⟨hu.1, hv.1, he⟩ with h | h
      · exact hu.2 h
      · exact hv.2 h

/-- Cost from the ordinary maximum matching in the overlap graph. -/
def MatchingCost (W : List WitnessTriple) (n : Nat) : Prop :=
  ∃ k, FiniteCover.Matching (FiniteCover.Overlap witnessSupport) W k ∧
    (∀ j, FiniteCover.Matching (FiniteCover.Overlap witnessSupport) W j → j ≤ k) ∧
    n = W.length - k

def Remaining (W : List WitnessTriple) (u : Nat) : List WitnessTriple :=
  W.filter (fun w => !(witnessSupport u w))

theorem best_cover (W : List WitnessTriple)
    (hdeg : ∀ d, (W.filter (witnessSupport d)).length ≤ 2) :
    ∃ (n : Nat) (D : List Nat),
      MatchingCost W n ∧ FiniteCover.Covers witnessSupport D W ∧
      D.length = n ∧
      (∀ E, FiniteCover.Covers witnessSupport E W → n ≤ E.length) := by
  have hne : ∀ w, w ∈ W → ∃ d, witnessSupport d w = true := by
    intro w _
    exact ⟨w.1, (witnessSupport_iff _ _).mpr (Or.inl rfl)⟩
  obtain ⟨k, D, hm, hmax, hc, he, hmin⟩ :=
    FiniteCover.minimum_cover_eq_vertices_sub_maximum_matching witnessSupport W hne hdeg
  exact ⟨D.length, D, ⟨k, hm, hmax, he⟩, hc, rfl, hmin⟩

private theorem remove_one (u : Nat) (E : List Nat) (hu : u ∈ E) :
    ∃ F : List Nat, (∀ d, d ≠ u → (d ∈ F ↔ d ∈ E)) ∧ F.length + 1 ≤ E.length := by
  induction E with
  | nil => simp at hu
  | cons a E ih =>
    rcases List.mem_cons.mp hu with he | he
    · subst a
      exact ⟨E, by intro d hd; simp [hd], by simp⟩
    · obtain ⟨F, hm, hl⟩ := ih he
      refine ⟨a :: F, ?_, ?_⟩
      · intro d hd
        simp only [List.mem_cons, hm d hd]
      · simp only [List.length_cons]
        omega

/-- A required deletion u costs one, then the surviving triples are an
ordinary degree-two cover problem. No duplicate-free premise on competitors. -/
theorem forced_cover (W : List WitnessTriple) (u : Nat)
    (hdeg : ∀ d, (W.filter (witnessSupport d)).length ≤ 2) :
    ∃ (n : Nat) (D : List Nat),
      MatchingCost (Remaining W u) n ∧
      FiniteCover.Covers witnessSupport D W ∧ u ∈ D ∧ D.length = 1 + n ∧
      (∀ E, FiniteCover.Covers witnessSupport E W → u ∈ E → 1 + n ≤ E.length) := by
  have hsub : (Remaining W u).Sublist W := List.filter_sublist
  have hdeg' : ∀ d, ((Remaining W u).filter (witnessSupport d)).length ≤ 2 := by
    intro d
    exact Nat.le_trans ((hsub.filter (witnessSupport d)).length_le) (hdeg d)
  obtain ⟨n, D, hcost, hc, hlen, hmin⟩ := best_cover (Remaining W u) hdeg'
  refine ⟨n, u :: D, hcost, ?_, by simp, ?_, ?_⟩
  · intro w hw
    cases hh : witnessSupport u w with
    | true => exact ⟨u, by simp, hh⟩
    | false =>
      have hr : w ∈ Remaining W u := by simp [Remaining, hw, hh]
      obtain ⟨d, hd, hhit⟩ := hc w hr
      exact ⟨d, by simp [hd], hhit⟩
  · simp only [List.length_cons, hlen]
    omega
  · intro E hE hu
    obtain ⟨F, hmem, hFlen⟩ := remove_one u E hu
    have hF : FiniteCover.Covers witnessSupport F (Remaining W u) := by
      intro w hw
      have hh := List.mem_filter.mp hw
      obtain ⟨d, hd, hhit⟩ := hE w hh.1
      have hne : d ≠ u := by
        intro he
        subst d
        simp [hhit] at hh
      exact ⟨d, (hmem d hne).mpr hd, hhit⟩
    have := hmin F hF
    omega

/-- The exact two-branch formula, including the no-diagonal case. -/
def CostFormula (A : Nat → Prop) (x B n : Nat) : Prop :=
  ((¬ ∃ u v, Diagonal A x u v) ∧ MatchingCost (allWitnesses A x B) n) ∨
  ∃ u v p q, Diagonal A x u v ∧ u < v ∧
    MatchingCost (Remaining (allWitnesses A x B) u) p ∧
    MatchingCost (Remaining (allWitnesses A x B) v) q ∧
    n = 1 + min p q

private theorem raw_optimum {A : Nat → Prop} {x B : Nat}
    (hS : IsSidon A) (hx : ¬ A x) (hB : Above A B) :
    ∃ D : List Nat, Repair A x D ∧
      (∀ E, Repair A x E → D.length ≤ E.length) ∧ CostFormula A x B D.length := by
  classical
  let W := allWitnesses A x B
  have hdeg : ∀ d, (W.filter (witnessSupport d)).length ≤ 2 :=
    fresh_witness_degree_two hS hx W (allWitnesses_nodup A x B)
      (fun w hw => (mem_allWitnesses hB w).mp hw)
  have hr := repair_iff hS hx hB
  by_cases hG : ∃ u v, Diagonal A x u v
  · obtain ⟨u, v, huv, hlt⟩ := ordered_diagonal hx hG
    have hdiag : ∀ D : List Nat,
        (∀ a b, Diagonal A x a b → a ∈ D ∨ b ∈ D) ↔ u ∈ D ∨ v ∈ D := by
      intro D
      constructor
      · intro h
        exact h u v huv
      · intro h a b hab
        rcases diagonal_unique hS huv hab with he | he
        · rcases he with ⟨rfl, rfl⟩
          exact h
        · rcases he with ⟨rfl, rfl⟩
          exact h.symm
    obtain ⟨p, P, hp, hPc, hPu, hPl, hPm⟩ := forced_cover W u hdeg
    obtain ⟨q, Q, hq, hQc, hQv, hQl, hQm⟩ := forced_cover W v hdeg
    have hPr : Repair A x P := (hr P).2 ⟨hPc, (hdiag P).2 (Or.inl hPu)⟩
    have hQr : Repair A x Q := (hr Q).2 ⟨hQc, (hdiag Q).2 (Or.inr hQv)⟩
    have hbound : ∀ E, Repair A x E → 1 + min p q ≤ E.length := by
      intro E hE
      obtain ⟨hc, hd⟩ := (hr E).1 hE
      rcases (hdiag E).1 hd with he | he
      · have h := hPm E hc he
        exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left p q) 1) h
      · have h := hQm E hc he
        exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right p q) 1) h
    rcases Nat.le_total p q with hle | hle
    · have hlen : P.length = 1 + min p q := by
        rw [Nat.min_eq_left hle]
        exact hPl
      exact ⟨P, hPr, (fun E hE => hlen ▸ hbound E hE),
        Or.inr ⟨u,v,p,q,huv,hlt,hp,hq,hlen⟩⟩
    · have hlen : Q.length = 1 + min p q := by
        rw [Nat.min_eq_right hle]
        exact hQl
      exact ⟨Q, hQr, (fun E hE => hlen ▸ hbound E hE),
        Or.inr ⟨u,v,p,q,huv,hlt,hp,hq,hlen⟩⟩
  · obtain ⟨n, D, hn, hc, hlen, hmin⟩ := best_cover W hdeg
    have hD : Repair A x D := (hr D).2
      ⟨hc, fun u v huv => False.elim (hG ⟨u,v,huv⟩)⟩
    refine ⟨D, hD, ?_, Or.inl ⟨hG, ?_⟩⟩
    · intro E hE
      rw [hlen]
      exact hmin E ((hr E).1 hE).1
    · rw [hlen]
      exact hn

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


/-- Full unconditional finite theorem for any fresh x, including interior x.
The minimum is attained by a duplicate-free list of actual old elements. -/
theorem exact_repair_optimum {A : Nat → Prop} {x B : Nat}
    (hS : IsSidon A) (hx : ¬ A x) (hB : Above A B) :
    ∃ D : List Nat, D.Nodup ∧ (∀ d, d ∈ D → A d) ∧ Repair A x D ∧
      (∀ E, Repair A x E → D.length ≤ E.length) ∧ CostFormula A x B D.length := by
  classical
  obtain ⟨D, hD, hmin, hcost⟩ := raw_optimum hS hx hB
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
  have hE : Repair A x E := by
    unfold Repair
    rw [hdel]
    exact hD
  have hEq : E.length = D.length :=
    Nat.le_antisymm (normalizedDeletion_length_le _ _) (hmin E hE)
  refine ⟨E, normalizedDeletion_nodup _ _, ?_, hE, ?_, ?_⟩
  · intro d hd
    exact ((hmem d).mp hd).1
  · intro F hF
    rw [hEq]
    exact hmin F hF
  · rw [hEq]
    exact hcost

end Sidon340.Interior

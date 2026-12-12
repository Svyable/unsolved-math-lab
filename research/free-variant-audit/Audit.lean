import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Antichain

/-! # Audit of proposed free Erdős variants (Dec 11, 2026)

Definitions are copied from the proposal under audit. Only the three
elementary statements are proved here: snug ⇒ antichain (123),
scale monotonicity (650), and multipartite antitonicity (629).
Everything else in the proposal is audited in `AUDIT.md`, not asserted.
-/

namespace Erdos123

/-- A nonempty finite set `A ⊆ ℕ` is `ε`-snug if every element lies below
`(1 + ε) * min A`. -/
def IsSnug (ε : ℝ) (A : Finset ℕ) : Prop :=
  ∃ hA : A.Nonempty, ∀ a ∈ A, (a : ℝ) < (1 + ε) * (A.min' hA : ℝ)

/-- Structural bridge: any positive `ε`-snug finset with `ε ≤ 1` is
automatically a divisibility antichain. -/
theorem snug_implies_antichain :
    ∀ {ε : ℝ} {A : Finset ℕ}, 0 < ε → ε ≤ 1 → (∀ a ∈ A, 0 < a) →
      IsSnug ε A → IsAntichain (· ∣ ·) (A : Set ℕ) := by
  intro ε A hε hε1 hpos hsnug
  obtain ⟨hA, hlt⟩ := hsnug
  intro x hx y hy hne hdvd
  have hxA : x ∈ A := hx
  have hyA : y ∈ A := hy
  have hminx : A.min' hA ≤ x := Finset.min'_le A x hxA
  have hxpos : 0 < x := hpos x hxA
  have hypos : 0 < y := hpos y hyA
  obtain ⟨c, hc⟩ := hdvd
  have hc2 : 2 ≤ c := by
    rcases Nat.lt_or_ge c 2 with h | h
    · interval_cases c
      · simp at hc
        omega
      · simp at hc
        exact (hne hc.symm).elim
    · exact h
  have hy2 : 2 * x ≤ y := by
    rw [hc]
    have h := Nat.mul_le_mul_left x hc2
    simpa [Nat.mul_comm] using h
  have h1 : (2 : ℝ) * (A.min' hA : ℝ) ≤ (y : ℝ) := by
    have h2 : 2 * A.min' hA ≤ y := le_trans (Nat.mul_le_mul_left 2 hminx) hy2
    exact_mod_cast h2
  have h2 : (y : ℝ) < (1 + ε) * (A.min' hA : ℝ) := hlt y hyA
  have h3 : (1 + ε) * (A.min' hA : ℝ) ≤ 2 * (A.min' hA : ℝ) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  linarith

-- Positive control: `{6, 10, 11}` is `1`-snug (11 < 2 * 6).
example : IsSnug 1 ({6, 10, 11} : Finset ℕ) := by
  refine ⟨⟨6, by decide⟩, ?_⟩
  have hmin : ({6, 10, 11} : Finset ℕ).min' ⟨6, by decide⟩ = 6 := by
    apply le_antisymm
    · apply Finset.min'_le
      decide
    · apply Finset.le_min'
      intro b hb
      fin_cases hb <;> norm_num
  intro a ha
  rw [hmin]
  fin_cases ha <;> norm_num

-- Boundary control: `ε = 1` is sharp; `{2, 4}` is not `1`-snug.
example : ¬ IsSnug 1 ({2, 4} : Finset ℕ) := by
  rintro ⟨hA, hlt⟩
  have h := hlt 4 (by decide)
  have hmin : ({2, 4} : Finset ℕ).min' hA = 2 := by
    apply le_antisymm
    · apply Finset.min'_le
      decide
    · apply Finset.le_min'
      intro b hb
      fin_cases hb <;> norm_num
  rw [hmin] at h
  norm_num at h

end Erdos123

namespace Erdos650

/-- Distinct matching of elements of `A` to multiples in `(x, x + L)`. -/
def HasMatching (A : Finset ℕ) (x L : ℝ) (r : ℕ) : Prop :=
  ∃ (a b : Fin r → ℕ),
    Function.Injective a ∧
    Function.Injective b ∧
    (∀ i, a i ∈ A) ∧
    (∀ i, x < (b i : ℝ) ∧ (b i : ℝ) < x + L) ∧
    (∀ i, a i ∣ b i)

/-- Scale-`c` generalization `f_c(m)`. -/
noncomputable def fScale (c : ℝ) (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (c * (N : ℝ)) r}

/-- Monotonicity of `f_c(m)` in the interval-length multiplier `c`. -/
theorem scale_mono :
    ∀ {c₁ c₂ : ℝ} {m : ℕ}, 0 < c₁ → c₁ ≤ c₂ → fScale c₁ m ≤ fScale c₂ m := by
  intro c₁ c₂ m _ hc
  apply csSup_le_csSup
  · refine ⟨m, ?_⟩
    intro r hr
    obtain ⟨a, b, ha_inj, -, ha_mem, -, -⟩ :=
      hr m (Finset.Icc 1 m) (by simp) (by
        intro a ha
        simp only [Finset.mem_Icc] at ha
        exact ha) 1 le_rfl
    have hcard : Fintype.card (Fin r) ≤ Fintype.card (Finset.Icc 1 m) :=
      Fintype.card_le_of_injective (fun i => ⟨a i, ha_mem i⟩)
        (fun i j hij => ha_inj (Subtype.ext_iff.mp hij))
    simp at hcard
    exact hcard
  · refine ⟨0, ?_⟩
    intro N A _ _ x _
    exact ⟨fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩
  · intro r hr N A hcard hA x hx
    obtain ⟨a, b, ha_inj, hb_inj, ha_mem, hb_mem, hdvd⟩ := hr N A hcard hA x hx
    refine ⟨a, b, ha_inj, hb_inj, ha_mem, fun i => ⟨(hb_mem i).1, ?_⟩, hdvd⟩
    have hN : (0 : ℝ) ≤ N := by positivity
    have hle : c₁ * (N : ℝ) ≤ c₂ * (N : ℝ) := mul_le_mul_of_nonneg_right hc hN
    linarith [(hb_mem i).2]

end Erdos650

namespace Erdos629

/-- `k`-choosability with lists of size at least `k`. -/
def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, k ≤ (L v).card) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/-- List chromatic number. -/
noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ IsKChoosable G m}

/-- `n(k)`: minimum vertex count of a bipartite graph with `χ_L > k`. -/
noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ (k : ℕ∞) < listChromaticNumber G}

/-- `r`-partite generalization `n_r(k)`. -/
noncomputable def nMultipartite (r k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable r ∧ (k : ℕ∞) < listChromaticNumber G}

theorem isKChoosable_mono {V : Type*} {G : SimpleGraph V} {k l : ℕ}
    (h : k ≤ l) (hk : IsKChoosable G k) : IsKChoosable G l :=
  fun L hL => hk L (fun v => le_trans h (hL v))

theorem lt_listChromaticNumber_of_not_isKChoosable {V : Type*}
    {G : SimpleGraph V} {k : ℕ} (h : ¬ IsKChoosable G (k + 1)) :
    (k : ℕ∞) < listChromaticNumber G := by
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ listChromaticNumber G := by
    apply le_sInf
    rintro _ ⟨m, rfl, hm⟩
    by_contra hlt
    have hmle : m ≤ k + 1 := by exact_mod_cast le_of_lt (not_le.mp hlt)
    exact h (isKChoosable_mono hmle hm)
  have hlt : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.lt_succ_self k
  exact lt_of_lt_of_le hlt hle

/-- `K_{q, q^q}` is not `q`-choosable (`q ≥ 1`). -/
theorem not_isKChoosable_completeBipartite (q : ℕ) (_hq : 1 ≤ q) :
    ¬ IsKChoosable (completeBipartiteGraph (Fin q) (Fin q → Fin q)) q := by
  intro hchoice
  classical
  set L : Fin q ⊕ (Fin q → Fin q) → Finset ℕ := fun v =>
    match v with
    | Sum.inl i => Finset.image (fun a : Fin q => (i : ℕ) * q + (a : ℕ)) Finset.univ
    | Sum.inr f => Finset.image (fun i : Fin q => (i : ℕ) * q + (f i : ℕ)) Finset.univ with hL
  have hcard : ∀ v, q ≤ (L v).card := by
    intro v
    cases v with
    | inl i =>
      have hinj : Set.InjOn (fun a : Fin q => (i : ℕ) * q + (a : ℕ)) ((Finset.univ : Finset (Fin q)) : Set (Fin q)) := by
        intro a _ b _ hab
        simp only at hab
        have hab' : (a : ℕ) = b := by omega
        exact Fin.ext hab'
      rw [Finset.card_image_of_injOn hinj]
      simp
    | inr f =>
      have hinj : Set.InjOn (fun i : Fin q => (i : ℕ) * q + (f i : ℕ)) ((Finset.univ : Finset (Fin q)) : Set (Fin q)) := by
        intro i _ j _ hij
        simp only at hij
        have hi := (f i).2
        have hj := (f j).2
        have hij' : (i : ℕ) = j := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · have h1 : (i : ℕ) * q + (f i : ℕ) < ((i : ℕ) + 1) * q := by
              have he : (i : ℕ) * q + q = ((i : ℕ) + 1) * q := by ring
              omega
            have h2 : ((i : ℕ) + 1) * q ≤ (j : ℕ) * q :=
              Nat.mul_le_mul_right q h
            omega
          · have h1 : (j : ℕ) * q + (f j : ℕ) < ((j : ℕ) + 1) * q := by
              have he : (j : ℕ) * q + q = ((j : ℕ) + 1) * q := by ring
              omega
            have h2 : ((j : ℕ) + 1) * q ≤ (i : ℕ) * q :=
              Nat.mul_le_mul_right q h
            omega
        exact Fin.ext hij'
      rw [Finset.card_image_of_injOn hinj]
      simp
  obtain ⟨c, hc_mem, hc_proper⟩ := hchoice L hcard
  have hleft : ∀ i : Fin q, ∃ a : Fin q, c (Sum.inl i) = (i : ℕ) * q + (a : ℕ) := by
    intro i
    have h := hc_mem (Sum.inl i)
    simp only [hL, Finset.mem_image, Finset.mem_univ, true_and] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, ha.symm⟩
  choose a ha using hleft
  have hright := hc_mem (Sum.inr a)
  simp only [hL, Finset.mem_image, Finset.mem_univ, true_and] at hright
  obtain ⟨j, hj⟩ := hright
  have hadj : (completeBipartiteGraph (Fin q) (Fin q → Fin q)).Adj
      (Sum.inl j) (Sum.inr a) := by
    simp [completeBipartiteGraph]
  exact hc_proper _ _ hadj (by rw [ha j, ← hj])

/-- The multipartite set is nonempty for `r ≥ 2`: transport
`K_{k+1, (k+1)^(k+1)}` to `Fin (q + q^q)`. -/
theorem nMultipartite_set_nonempty (r k : ℕ) (hr : 2 ≤ r) :
    {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable r ∧
      (k : ℕ∞) < listChromaticNumber G}.Nonempty := by
  classical
  set q := k + 1 with hq_def
  have hq : 1 ≤ q := Nat.succ_pos k
  have hcard : Fintype.card (Fin q ⊕ (Fin q → Fin q)) = q + q ^ q := by
    simp [Fintype.card_sum]
  set e : (Fin q ⊕ (Fin q → Fin q)) ≃ Fin (q + q ^ q) :=
    Fintype.equivFinOfCardEq hcard with he
  set G₀ := completeBipartiteGraph (Fin q) (Fin q → Fin q) with hG₀
  set G : SimpleGraph (Fin (q + q ^ q)) := G₀.comap e.symm with hG
  refine ⟨q + q ^ q, G, ?_, ?_⟩
  · have hcol2 : G₀.Colorable 2 := by
      refine ⟨⟨fun v => match v with | Sum.inl _ => 0 | Sum.inr _ => 1, ?_⟩⟩
      intro u v huv
      rw [hG₀] at huv
      cases u <;> cases v
      · simp [completeBipartiteGraph] at huv
      · show (SimpleGraph.completeGraph (Fin 2)).Adj 0 1
        decide
      · show (SimpleGraph.completeGraph (Fin 2)).Adj 1 0
        decide
      · simp [completeBipartiteGraph] at huv
    obtain ⟨col⟩ := hcol2.mono hr
    refine ⟨⟨fun w => col (e.symm w), ?_⟩⟩
    intro u v huv
    rw [hG] at huv
    exact col.valid huv
  · apply lt_listChromaticNumber_of_not_isKChoosable
    intro hchoice
    apply not_isKChoosable_completeBipartite q hq
    intro L hL
    obtain ⟨c, hc_mem, hc_proper⟩ := hchoice (fun w => L (e.symm w))
      (fun w => hL (e.symm w))
    refine ⟨fun v => c (e v), fun v => ?_, fun u v huv => ?_⟩
    · have h := hc_mem (e v)
      simpa using h
    · have hadj : G.Adj (e u) (e v) := by
        show G₀.Adj (e.symm (e u)) (e.symm (e v))
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact huv
      exact hc_proper _ _ hadj

/-- Antitonicity of `n_r(k)` in `r`, matching `n(k)` at `r = 2`. -/
theorem multipartite_antitone :
    (∀ k : ℕ, nMultipartite 2 k = n k) ∧
    (∀ {r₁ r₂ k : ℕ}, 2 ≤ r₁ → r₁ ≤ r₂ → nMultipartite r₂ k ≤ nMultipartite r₁ k) := by
  constructor
  · intro k
    rfl
  · intro r₁ r₂ k hr₁ hr
    obtain ⟨m, hm⟩ := nMultipartite_set_nonempty r₁ k hr₁
    have hmem : nMultipartite r₁ k ∈
        {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable r₁ ∧
          (k : ℕ∞) < listChromaticNumber G} :=
      Nat.sInf_mem ⟨m, hm⟩
    obtain ⟨G, hGcol, hGχ⟩ := hmem
    apply Nat.sInf_le
    exact ⟨G, hGcol.mono hr, hGχ⟩

#print axioms Erdos123.snug_implies_antichain
#print axioms Erdos650.scale_mono
#print axioms Erdos629.multipartite_antitone

end Erdos629

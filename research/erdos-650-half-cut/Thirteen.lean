import BoundaryDefect
import HalfCut

set_option warningAsError true

namespace Erdos650Thirteen
open Finset Erdos650HalfCut Erdos650BoundaryDefect

/-- All proper subsets of thirteen are already covered by the twelve theorem. -/
theorem hall_of_total (A : Finset ℕ) (k D : ℕ)
    (hs : A.card ≤ 13) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ D)
    (ht : A.card ≤ (neighbors A k D).card) :
    ∃ f : (↑A : Set ℕ) → ℕ, Function.Injective f ∧
      ∀ a, k < f a ∧ f a < k+3*D ∧ a.val ∣ f a := by
  classical
  let t (a : (↑A : Set ℕ)) : Finset ℕ := (Ioo k (k+3*D)).filter (fun b => a.val ∣ b)
  suffices hm : ∀ s : Finset (↑A : Set ℕ), s.card ≤ (s.biUnion t).card by
    obtain ⟨f, hi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hm
    refine ⟨f, hi, fun a => ?_⟩
    simpa [t, and_assoc] using hf a
  intro s
  let B := s.image (fun a => a.val)
  have sub : B ⊆ A := by
    intro a ha'
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha'
    exact u.property
  have sz : B.card = s.card := card_image_of_injective _ Subtype.val_injective
  have eu : s.biUnion t = neighbors B k D := by
    ext v
    constructor
    · intro hv
      obtain ⟨a,ha',h⟩ := mem_biUnion.mp hv
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,a.val,mem_image_of_mem _ ha',(mem_filter.mp h).2⟩
    · intro hv
      obtain ⟨hb,a,ha',hd⟩ := mem_filter.mp hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha'
      exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hb,hd⟩⟩
  rw [eu,← sz]
  by_cases hB : B.card ≤ 12
  · obtain ⟨f,hi,hf⟩ := integer_matching B D k hB (fun a h => ha a (sub h))
    let g (a : (↑B : Set ℕ)) : (↑(neighbors B k D) : Set ℕ) :=
      ⟨f a,mem_filter.mpr ⟨mem_Ioo.mpr ⟨(hf a).1,(hf a).2.1⟩,a.val,a.property,(hf a).2.2⟩⟩
    have hgi : Function.Injective g := fun _ _ h => hi (congrArg Subtype.val h)
    simpa using Fintype.card_le_of_injective _ hgi
  · rw [eq_of_subset_of_card_le sub (by omega)]
    exact ht

/-- A certified inner integer window works in the original open real interval. -/
theorem lift_window (A : Finset ℕ) (x : ℝ) (N k D : ℕ) (hx : 1 ≤ x)
    (hs : A.card ≤ 13) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ D)
    (hl : ⌊x⌋₊ ≤ k) (hr : k+3*D ≤ ⌊x⌋₊+3*N)
    (ht : A.card ≤ (neighbors A k D).card) :
    HasMatching A x (3 * (N : ℝ)) A.card := by
  classical
  obtain ⟨f,hfi,hf⟩ := hall_of_total A k D hs ha ht
  let e : Fin A.card ≃ (↑A : Set ℕ) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => (e i).val, f ∘ e, Subtype.val_injective.comp e.injective,
    hfi.comp e.injective, fun i => (e i).property, ?_, fun i => (hf (e i)).2.2⟩
  intro i
  have hk := Nat.floor_le (show 0 ≤ x by linarith)
  have hlt := Nat.lt_floor_add_one x
  obtain ⟨hlo,hhi,_⟩ := hf (e i)
  change x < (f (e i) : ℝ) ∧ (f (e i) : ℝ) < x+3*(N:ℝ)
  constructor
  · have hh : ((⌊x⌋₊+1 : ℕ) : ℝ) ≤ (f (e i) : ℝ) := by
      exact_mod_cast (show ⌊x⌋₊+1 ≤ f (e i) by omega)
    push_cast at hh
    exact hlt.trans_le hh
  · have hh : (f (e i) : ℝ) < ((⌊x⌋₊+3*N : ℕ) : ℝ) := by
      exact_mod_cast (show f (e i) < ⌊x⌋₊+3*N by omega)
    push_cast at hh
    linarith

theorem matching_two_cuts (A : Finset ℕ) (x : ℝ) (N k D : ℕ) (hx : 1 ≤ x)
    (hs : A.card ≤ 13) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ D) (hd : 0 < D)
    (hl : ⌊x⌋₊ ≤ k) (hr : k+3*D ≤ ⌊x⌋₊+3*N)
    (hc : k+D ∈ neighbors A k D) (hc' : k+2*D ∈ neighbors A k D) :
    HasMatching A x (3 * (N : ℝ)) A.card :=
  lift_window A x N k D hx hs ha hl hr (two_cut_thirteen A k D hd ha hs hc hc')

theorem matching_aligned (A : Finset ℕ) (x : ℝ) (N k D : ℕ) (hx : 1 ≤ x)
    (hs : A.card ≤ 13) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ D)
    (hl : ⌊x⌋₊ ≤ k) (hr : k+3*D ≤ ⌊x⌋₊+3*N) (hm : D∈A) (hk : D∣k) :
    HasMatching A x (3 * (N : ℝ)) A.card :=
  lift_window A x N k D hx hs ha hl hr
    (aligned_thirteen A k D (ha D hm).1 ha hs hm hk)

/-- A counterexample has to miss at least one of the two cuts, even after
shortening to the largest actual stride and moving the integer start. -/
def Residual : Prop :=
  ∀ (A : Finset ℕ) (k D : ℕ), 1 ≤ k → A.card = 13 →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ D) → D ∈ A → ¬ D ∣ k →
    (k+D ∉ neighbors A k D ∨ k+2*D ∉ neighbors A k D) →
    13 ≤ (neighbors A k D).card

theorem thirteen_of_residual (h : Residual) (A : Finset ℕ) (x : ℝ) (N : ℕ)
    (hx : 1 ≤ x) (hs : A.card = 13) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    HasMatching A x (3 * (N : ℝ)) 13 := by
  have hn : A.Nonempty := card_pos.mp (by omega)
  let D := A.max' hn
  let k := ⌊x⌋₊
  have hm : D ∈ A := max'_mem _ _
  have hd := ha D hm
  have hb : ∀ a ∈ A, 1 ≤ a ∧ a ≤ D :=
    fun a h' => ⟨(ha a h').1, le_max' A a h'⟩
  have hk : 1 ≤ k := Nat.le_floor (by simpa using hx)
  rw [← hs]
  apply lift_window A x N k D hx hs.le hb (Nat.le_refl _) (by omega)
  by_cases hdiv : D ∣ k
  · exact aligned_thirteen A k D hd.1 hb hs.le hm hdiv
  by_cases hboth : k+D ∈ neighbors A k D ∧ k+2*D ∈ neighbors A k D
  · exact two_cut_thirteen A k D hd.1 hb hs.le hboth.1 hboth.2
  rw [hs]
  exact h A k D hk hs hb hm hdiv (by by_cases hh : k+D ∈ neighbors A k D; exact Or.inr (fun hy => hboth ⟨hh,hy⟩); exact Or.inl hh)

def Universal : Prop := ∀ (N : ℕ) (A : Finset ℕ), A.card = 13 →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (3*(N:ℝ)) 13

theorem universal_iff : Universal ↔ Residual := by
  classical
  constructor
  · intro h A k D hk hs ha _ _ _
    obtain ⟨a,b,_,hb,hmem,hwin,hdiv⟩ := h D A hs ha (k:ℝ) (by exact_mod_cast hk)
    have hneigh (i : Fin 13) : b i ∈ neighbors A k D := by
      obtain ⟨lo,hi⟩ := hwin i
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩,
        a i,hmem i,hdiv i⟩
    let f (i : Fin 13) : (↑(neighbors A k D) : Set ℕ) := ⟨b i,hneigh i⟩
    have fi : Function.Injective f := fun _ _ he => hb (congrArg Subtype.val he)
    simpa using Fintype.card_le_of_injective f fi
  · intro h N A hs ha x hx
    exact thirteen_of_residual h A x N hx hs ha

/-- The only remaining implication concerns an integer start, actual
maximum D, nonzero remainder, and at least one empty cut. -/
theorem fScale_thirteen_iff : fScale 3 13 = 13 ↔ Residual := by
  classical
  rw [← universal_iff]
  let S := {r : ℕ | ∀ (N : ℕ) (A : Finset ℕ), A.card = 13 →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (3*(N:ℝ)) r}
  have upper : ∀ r ∈ S, r ≤ 13 := by
    intro r hr
    let A : Finset ℕ := Icc 1 13
    have hA : A.card = 13 := by decide
    obtain ⟨a,_,hai,_,ha,_⟩ :=
      hr 13 A hA (fun _ h => mem_Icc.mp h) 1 (by norm_num)
    have hi : Function.Injective (fun i => (⟨a i, ha i⟩ : (↑A : Set ℕ))) :=
      fun _ _ eq => hai (congrArg Subtype.val eq)
    have hc := Fintype.card_le_of_injective _ hi
    simpa [hA] using hc
  change sSup S = 13 ↔ (13:ℕ) ∈ S
  constructor
  · intro eq
    by_contra hn
    have hz : (0:ℕ) ∈ S := by
      intro N A _ _ x _
      exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
        fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    have hh : sSup S ≤ 12 := csSup_le ⟨0,hz⟩ (by
      intro r hr
      have := upper r hr
      have hne : r ≠ 13 := by rintro rfl; exact hn hr
      omega)
    omega
  · intro hm
    exact le_antisymm (csSup_le ⟨13,hm⟩ upper) (le_csSup ⟨13,upper⟩ hm)

#print axioms universal_iff
#print axioms fScale_thirteen_iff
#print axioms hall_of_total
#print axioms lift_window
#print axioms matching_two_cuts
#print axioms matching_aligned
#print axioms thirteen_of_residual
end Erdos650Thirteen

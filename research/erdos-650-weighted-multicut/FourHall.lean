import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
Full four-block transport for Erdős #650's scaled open-interval variant.
The HasMatching/fScale interface is identical, up to namespace, to
Svyable/unsolved-math-lab PR #99 at 4911121d8841980d9af4215ecae12a4990db9c3b,
research/erdos-650-123-1005/Erdos650Nine.lean. The finite Hall, crossing,
and floor transport scaffold is adapted from that same-repository proof.
New mathematical scope: all m ≤ 18 in an open interval of length 4N.
No proof status is inherited; certification requires this file's exact-commit audit.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos650.WeightedMulticut

def HasMatching (A : Finset ℕ) (x L : ℝ) (r : ℕ) : Prop :=
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧ (∀ i, x < (b i : ℝ) ∧ (b i : ℝ) < x + L) ∧
    (∀ i, a i ∣ b i)

noncomputable def fScale (c : ℝ) (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (c * (N : ℝ)) r}

/-- Integer form of the arithmetic-geometric mean rounding step. -/
theorem pair_sum_lower {a b q r : ℕ} (hr : 0 < r)
    (hp : q ≤ a*b) (hcut : (r-1)^2 < 4*q) : r ≤ a+b := by
  by_contra! hbad
  have hle : a+b ≤ r-1 := by omega
  have hp' : (q : ℤ) ≤ (a : ℤ)*b := by exact_mod_cast hp
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hle' : (a : ℤ)+(b : ℤ) ≤ (r : ℤ)-1 := by
    have : (a : ℤ)+(b : ℤ) ≤ ((r-1 : ℕ) : ℤ) := by exact_mod_cast hle
    rw [Nat.cast_sub (by omega), Nat.cast_one] at this
    exact this
  have hcut' : ((r : ℤ)-1)^2 < 4*(q : ℤ) := by
    have hh : (((r-1 : ℕ) : ℤ))^2 < 4*(q : ℤ) := by exact_mod_cast hcut
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hh
    exact hh
  have hmul := mul_nonneg
    (show 0 ≤ (r : ℤ)-1-((a : ℤ)+b) by omega)
    (show 0 ≤ (r : ℤ)-1+((a : ℤ)+b) by omega)
  nlinarith [sq_nonneg ((a : ℤ)-b)]

/-- Two disjoint cuts suffice through eighteen, even after the final-boundary loss. -/
theorem four_capacity (s a b c d : ℕ) (hs : s ≤ 18)
    (hleft : s ≤ a*b) (hright : s-1 ≤ c*d) : s ≤ a+b+c+d := by
  interval_cases s
  · omega
  · have h₁ := pair_sum_lower (r := 2) (by decide) hleft (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 3) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 2) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 4) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 3) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 4) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 4) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 5) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 4) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 5) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 5) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 6) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 5) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 6) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 6) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 6) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 6) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 7) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 6) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 7) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 7) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 7) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 7) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 8) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 7) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 8) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 8) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 8) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 8) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 8) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 8) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 9) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 8) (by decide) hright (by decide)
    omega
  · have h₁ := pair_sum_lower (r := 9) (by decide) hleft (by decide)
    have h₂ := pair_sum_lower (r := 9) (by decide) hright (by decide)
    omega

/-- Necessary cut counts alone permit nineteen strides and only eighteen marks. -/
theorem nineteen_occupancy_wall :
    19 ≤ 4*5 ∧ 19 ≤ 5*4 ∧ 19-1 ≤ 4*5 ∧ 4+5+4+5 < (19 : ℕ) := by decide

private def lastMultiple (k a : ℕ) : ℕ := k - k % a

private lemma lastMultiple_dvd (k a : ℕ) : a ∣ lastMultiple k a := by
  refine ⟨k/a, ?_⟩
  have h := Nat.mod_add_div k a
  unfold lastMultiple
  omega

private lemma lastMultiple_bounds (k a : ℕ) (ha : 0 < a) :
    lastMultiple k a ≤ k ∧ k < lastMultiple k a + a := by
  have h := Nat.mod_lt k ha
  have h' := Nat.mod_le k a
  unfold lastMultiple
  omega

/-- Full matching in an integer open window, with an arbitrary ambient endpoint. -/
theorem integer_matching_four (A : Finset ℕ) (N k : ℕ) (hA : A.card ≤ 18)
    (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    ∃ f : (↑A : Set ℕ) → ℕ, Function.Injective f ∧
      ∀ a, k < f a ∧ f a < k+4*N ∧ a.val ∣ f a := by
  classical
  let t (a : (↑A : Set ℕ)) : Finset ℕ :=
    (Finset.Ioo k (k+4*N)).filter (fun b => a.val ∣ b)
  suffices hm : ∀ s : Finset (↑A : Set ℕ), s.card ≤ (s.biUnion t).card by
    obtain ⟨f, hi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hm
    refine ⟨f, hi, fun a => ?_⟩
    have h := hf a
    simpa [t, and_assoc] using h
  intro s
  let G := s.biUnion t
  let L := G.filter (fun b => b ≤ k+N)
  let M := G.filter (fun b => k+N < b ∧ b ≤ k+2*N)
  let R := G.filter (fun b => k+2*N < b ∧ b ≤ k+3*N)
  let V := G.filter (fun b => k+3*N < b)
  have hLM : Disjoint L M := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [L, M, Finset.mem_filter] at hb hc
    omega
  have hLMR : Disjoint (L ∪ M) R := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [Finset.mem_union, L, M, R, Finset.mem_filter] at hb hc
    rcases hb with h | h <;> omega
  have hLMRV : Disjoint (L ∪ M ∪ R) V := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [Finset.mem_union, L, M, R, V, Finset.mem_filter] at hb hc
    rcases hb with (h | h) | h <;> omega
  have heq : L ∪ M ∪ R ∪ V = G := by
    ext b
    by_cases hb : b ∈ G
    · (simp [L, M, R, V, hb]; omega)
    · simp [L, M, R, V, hb]
  have hG : L.card + M.card + R.card + V.card = G.card := by
    rw [← Finset.card_union_of_disjoint hLM, ← Finset.card_union_of_disjoint hLMR,
      ← Finset.card_union_of_disjoint hLMRV, heq]
  have hN (a : (↑A : Set ℕ)) : 1 ≤ a.val ∧ a.val ≤ N := ha a.val a.property
  have memG {a : (↑A : Set ℕ)} {b : ℕ} (hs : a ∈ s) (hb : k < b)
      (hb' : b < k+4*N) (hd : a.val ∣ b) : b ∈ G := by
    exact Finset.mem_biUnion.mpr ⟨a, hs,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb,hb'⟩,hd⟩⟩
  let pair (cut : ℕ) (a : (↑A : Set ℕ)) : ℕ × ℕ :=
    (lastMultiple cut a.val, lastMultiple cut a.val + a.val)
  have pairinj (cut : ℕ) : Function.Injective (pair cut) := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [pair] at h1 h2
    apply Subtype.ext
    omega
  have h₁ : s.card ≤ L.card*M.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+N)) ?_ (pairinj _).injOn
    intro a hsa
    change a ∈ s at hsa
    have ⟨ha0, han⟩ := hN a
    have ⟨hl, hr⟩ := lastMultiple_bounds (k+N) a.val (by omega)
    have hd := lastMultiple_dvd (k+N) a.val
    change pair (k+N) a ∈ L ×ˢ M
    rw [Finset.mem_product]
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega) hd, hl⟩,
      Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega) (dvd_add hd (dvd_refl _)),
         hr, by omega⟩⟩
  let s' := s.filter (fun a => a.val < N)
  have hdropped : s.card ≤ s'.card + 1 := by
    by_cases h : ∃ a ∈ s, a.val = N
    · obtain ⟨a, hsa, haN⟩ := h
      have he : s' = s.erase a := by
        ext b
        simp only [s', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hb, hlt⟩
          refine ⟨fun eq => ?_, hb⟩
          subst b
          omega
        · rintro ⟨hne, hb⟩
          refine ⟨hb, lt_of_le_of_ne (hN b).2 ?_⟩
          intro hval
          exact hne (Subtype.ext (hval.trans haN.symm))
      rw [he, Finset.card_erase_add_one hsa]
    · have he : s' = s := by
        ext b
        simp only [s', Finset.mem_filter]
        exact ⟨And.left, fun hb => ⟨hb,
          lt_of_le_of_ne (hN b).2 (fun eq => h ⟨b,hb,eq⟩)⟩⟩
      rw [he]
      omega
  have h₂ : s'.card ≤ R.card*V.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+3*N)) ?_ (pairinj _).injOn
    intro a hsa
    change a ∈ s' at hsa
    obtain ⟨has, han⟩ := Finset.mem_filter.mp hsa
    have ⟨ha0, _⟩ := hN a
    have ⟨hl, hr⟩ := lastMultiple_bounds (k+3*N) a.val (by omega)
    have hd := lastMultiple_dvd (k+3*N) a.val
    change pair (k+3*N) a ∈ R ×ˢ V
    rw [Finset.mem_product]
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG has (by omega) (by omega) hd, by omega, hl⟩,
      Finset.mem_filter.mpr ⟨memG has (by omega) (by omega) (dvd_add hd (dvd_refl _)), hr⟩⟩
  have hcard : s.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun a _ => a.property) ?_
    exact Subtype.val_injective.injOn
  change s.card ≤ G.card
  rw [← hG]
  exact four_capacity _ _ _ _ _ (hcard.trans hA) h₁ (by omega)

/-- The full all-N theorem, retaining both strict endpoints and real starts. -/
theorem full_matching_four (A : Finset ℕ) (N : ℕ) (x : ℝ)
    (hA : A.card ≤ 18) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (hx : 1 ≤ x) :
    ∃ f : (↑A : Set ℕ) → ℕ, Function.Injective f ∧
      ∀ a, x < (f a : ℝ) ∧ (f a : ℝ) < x+4*(N : ℝ) ∧ a.val ∣ f a := by
  classical
  let k := ⌊x⌋₊
  obtain ⟨f, hfi, hf⟩ := integer_matching_four A N k hA ha
  refine ⟨f,hfi,?_⟩
  intro a
  have hzero : 0 ≤ x := by linarith
  have hk : (k : ℝ) ≤ x := Nat.floor_le hzero
  have hlt : x < (k : ℝ)+1 := Nat.lt_floor_add_one x
  obtain ⟨hlo,hhi,hd⟩ := hf a
  refine ⟨?_,?_,hd⟩
  · have hh : ((k+1 : ℕ) : ℝ) ≤ (f a : ℝ) := by exact_mod_cast hlo
    push_cast at hh
    exact hlt.trans_le hh
  · have hh : (f a : ℝ) < ((k+4*N : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at hh
    linarith

theorem hasMatching_four (m N : ℕ) (A : Finset ℕ) (hm : m ≤ 18)
    (hA : A.card = m) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (x : ℝ) (hx : 1 ≤ x) :
    HasMatching A x (4*(N : ℝ)) m := by
  classical
  obtain ⟨f,hfi,hf⟩ := full_matching_four A N x (by omega) ha hx
  let e : Fin m ≃ (↑A : Set ℕ) :=
    (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  refine ⟨fun i => (e i).val, f ∘ e, Subtype.val_injective.comp e.injective,
    hfi.comp e.injective, fun i => (e i).property, ?_, fun i => (hf (e i)).2.2⟩
  intro i
  exact ⟨(hf (e i)).1,(hf (e i)).2.1⟩

/-- Exact universal matching number for the four-length variant through eighteen. -/
theorem fScale_four_of_le_eighteen (m : ℕ) (hm : m ≤ 18) : fScale 4 m = m := by
  have hvalid : ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x →
      HasMatching A x (4 * (N : ℝ)) m := by
    intro N A hA ha x hx
    exact hasMatching_four m N A hm hA ha x hx
  have hupper (r : ℕ) (hr : ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x →
      HasMatching A x (4 * (N : ℝ)) r) : r ≤ m := by
    let A : Finset ℕ := Finset.Icc 1 m
    have hA : A.card = m := by simp [A]
    obtain ⟨a,_,hai,_,ha,_,_⟩ :=
      hr m A hA (by intro a ha; exact Finset.mem_Icc.mp ha) 1 (by norm_num)
    have hi : Function.Injective (fun i => (⟨a i, ha i⟩ : (↑A : Set ℕ))) :=
      fun _ _ eq => hai (congrArg Subtype.val eq)
    have hc := Fintype.card_le_of_injective _ hi
    simpa [hA] using hc
  unfold fScale
  apply le_antisymm
  · exact csSup_le ⟨m,hvalid⟩ (fun r hr => hupper r hr)
  · exact le_csSup ⟨m,fun r hr => hupper r hr⟩ hvalid

theorem fScale_four_eighteen : fScale 4 18 = 18 :=
  fScale_four_of_le_eighteen 18 (by decide)

end Erdos650.WeightedMulticut

#print axioms Erdos650.WeightedMulticut.pair_sum_lower
#print axioms Erdos650.WeightedMulticut.four_capacity
#print axioms Erdos650.WeightedMulticut.nineteen_occupancy_wall
#print axioms Erdos650.WeightedMulticut.integer_matching_four
#print axioms Erdos650.WeightedMulticut.full_matching_four
#print axioms Erdos650.WeightedMulticut.hasMatching_four
#print axioms Erdos650.WeightedMulticut.fScale_four_of_le_eighteen
#print axioms Erdos650.WeightedMulticut.fScale_four_eighteen

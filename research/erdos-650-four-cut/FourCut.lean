/- Four-length open-window matching through eighteen.
   Extends the written multicut argument in Lab #114 at
   c44a36bea3912f48097801833d473a75d695da15. Integer Hall carriers and
   real floor transport adapt the same-repository #99 and #130 proofs.
   No proof status is transferred from those donors. -/
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

set_option warningAsError true
set_option maxHeartbeats 6000000

namespace Erdos650FourCut

def HasMatching (A : Finset ℕ) (x L : ℝ) (r : ℕ) : Prop :=
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧ (∀ i, x < (b i : ℝ) ∧ (b i : ℝ) < x + L) ∧
    (∀ i, a i ∣ b i)

noncomputable def fScale (c : ℝ) (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (c * (N : ℝ)) r}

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

/-- Integer-rounded AM-GM. The strict square bound forces the next integer sum. -/
theorem pair_sum_ge {a b q r : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 1 ≤ r) (hp : q ≤ a*b) (hgap : (r-1)^2 < 4*q) :
    r ≤ a+b := by
  by_contra! h
  have hle : a+b ≤ r-1 := by omega
  have hmul := mul_nonneg (show 0 ≤ r-1-(a+b) by omega)
    (show 0 ≤ r-1+(a+b) by omega)
  nlinarith [sq_nonneg (a-b)]

/-- Two disjoint cuts, with at most one lost stride at the final open endpoint,
already force Hall through eighteen. -/
theorem four_profile (s a b c d : ℕ) (hs : s ≤ 18)
    (h₁ : s ≤ a*b) (h₂ : s ≤ c*d+1) : s ≤ a+b+c+d := by
  have hab : (s : ℤ) ≤ (a : ℤ)*b := by exact_mod_cast h₁
  have hcd : (s : ℤ)-1 ≤ (c : ℤ)*d := by
    have : (s : ℤ) ≤ (c : ℤ)*d+1 := by exact_mod_cast h₂
    omega
  have ha := Int.natCast_nonneg a
  have hb := Int.natCast_nonneg b
  have hc := Int.natCast_nonneg c
  have hd := Int.natCast_nonneg d
  by_cases h18 : s = 18
  · subst s
    have hleft := pair_sum_ge (r := 9) ha hb (by norm_num) hab (by norm_num)
    have hright := pair_sum_ge (r := 9) hc hd (by norm_num) hcd (by norm_num)
    omega
  · by_contra! hbad
    have hsize : (a : ℤ)+b+c+d ≤ 16 := by omega
    have hfail : (a : ℤ)+b+c+d ≤ (s : ℤ)-1 := by omega
    have habsq : 4*(s : ℤ) ≤ ((a : ℤ)+b)^2 := by
      nlinarith [sq_nonneg ((a : ℤ)-b)]
    have hcdsq : 4*((s : ℤ)-1) ≤ ((c : ℤ)+d)^2 := by
      nlinarith [sq_nonneg ((c : ℤ)-d)]
    have hcross : 4*((s : ℤ)-1) ≤ ((a : ℤ)+b)*((c : ℤ)+d) := by
      rcases le_total ((a : ℤ)+b) ((c : ℤ)+d) with hle | hle
      · have hm := mul_nonneg (show 0 ≤ (a : ℤ)+b by omega)
          (sub_nonneg.mpr hle)
        nlinarith only [hm,habsq]
      · have hm := mul_nonneg (show 0 ≤ (c : ℤ)+d by omega)
          (sub_nonneg.mpr hle)
        nlinarith only [hm,hcdsq]
    have hmul := mul_nonneg (sub_nonneg.mpr hsize)
      (show 0 ≤ (a : ℤ)+b+c+d by omega)
    nlinarith only [habsq,hcdsq,hcross,hmul,hfail]

/-- Adjacent-block occupancy alone is insufficient at nineteen. -/
theorem occupancy_wall : ∃ a b c d : ℕ,
    19 ≤ a*b ∧ 19 ≤ b*c ∧ 18 ≤ c*d ∧ a+b+c+d < 19 := by
  exact ⟨4,5,4,5,by decide⟩

theorem integer_matching (A : Finset ℕ) (N k : ℕ) (hA : A.card ≤ 18)
    (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    ∃ f : (↑A : Set ℕ) → ℕ, Function.Injective f ∧
      ∀ a, k < f a ∧ f a < k+4*N ∧ a.val ∣ f a := by
  classical
  let t (a : (↑A : Set ℕ)) : Finset ℕ := (Finset.Ioo k (k+4*N)).filter (fun b => a.val ∣ b)
  suffices hm : ∀ s : Finset (↑A : Set ℕ), s.card ≤ (s.biUnion t).card by
    obtain ⟨f, hi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hm
    refine ⟨f, hi, fun a => ?_⟩
    have h := hf a
    simpa [t, and_assoc] using h
  intro s
  let G := s.biUnion t
  let L := G.filter (fun b => b ≤ k+N)
  let M := G.filter (fun b => k+N < b ∧ b ≤ k+2*N)
  let U := G.filter (fun b => k+2*N < b ∧ b ≤ k+3*N)
  let R := G.filter (fun b => k+3*N < b)
  have hLM : Disjoint L M := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [L, M, Finset.mem_filter] at hb hc
    omega
  have hMU : Disjoint (L ∪ M) U := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [Finset.mem_union, L, M, U, Finset.mem_filter] at hb hc
    rcases hb with h | h <;> omega
  have hUR : Disjoint (L ∪ M ∪ U) R := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [Finset.mem_union, L, M, U, R, Finset.mem_filter] at hb hc
    rcases hb with (h | h) | h <;> omega
  have heq : L ∪ M ∪ U ∪ R = G := by
    ext b
    by_cases hb : b ∈ G
    · (simp [L, M, U, R, hb]; omega)
    · simp [L, M, U, R, hb]
  have hG : L.card + M.card + U.card + R.card = G.card := by
    rw [← Finset.card_union_of_disjoint hLM,
      ← Finset.card_union_of_disjoint hMU,
      ← Finset.card_union_of_disjoint hUR, heq]
  have hN (a : (↑A : Set ℕ)) : 1 ≤ a.val ∧ a.val ≤ N := ha a.val a.property
  have memG {a : (↑A : Set ℕ)} {b : ℕ} (hs : a ∈ s) (hb : k < b)
      (hb' : b < k+4*N) (hd : a.val ∣ b) : b ∈ G := by
    exact Finset.mem_biUnion.mpr ⟨a, hs, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb,hb'⟩,hd⟩⟩
  let pair (c : ℕ) (a : (↑A : Set ℕ)) : ℕ × ℕ :=
    (lastMultiple c a.val, lastMultiple c a.val + a.val)
  have pairinj (c : ℕ) : Function.Injective (pair c) := by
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
  have h₂ : s'.card ≤ U.card*R.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+3*N)) ?_ (pairinj _).injOn
    intro a hsa
    change a ∈ s' at hsa
    obtain ⟨has, han⟩ := Finset.mem_filter.mp hsa
    have ⟨ha0, _⟩ := hN a
    have ⟨hl, hr⟩ := lastMultiple_bounds (k+3*N) a.val (by omega)
    have hd := lastMultiple_dvd (k+3*N) a.val
    change pair (k+3*N) a ∈ U ×ˢ R
    rw [Finset.mem_product]
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG has (by omega) (by omega) hd, by omega, hl⟩,
      Finset.mem_filter.mpr ⟨memG has (by omega) (by omega) (dvd_add hd (dvd_refl _)), hr⟩⟩
  have hcard : s.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun a _ => a.property) ?_
    exact Subtype.val_injective.injOn
  rw [← hG]
  exact four_profile _ _ _ _ _ (hcard.trans hA) h₁ (by omega)


theorem fScale_four_of_le_eighteen (m : ℕ) (hm : m ≤ 18) : fScale 4 m = m := by
  have hvalid : ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (4 * (N : ℝ)) m := by
    intro N A hA hb x hx
    classical
    let k := ⌊x⌋₊
    obtain ⟨f, hfi, hf⟩ := integer_matching A N k (hA.le.trans hm) hb
    let e : Fin m ≃ (↑A : Set ℕ) :=
      (Fintype.equivFinOfCardEq (by simpa using hA)).symm
    refine ⟨fun i => (e i).val, f ∘ e, Subtype.val_injective.comp e.injective,
      hfi.comp e.injective, fun i => (e i).property, ?_, fun i => (hf (e i)).2.2⟩
    intro i
    have hzero : 0 ≤ x := by linarith
    have hk : (k : ℝ) ≤ x := Nat.floor_le hzero
    have hlt : x < (k : ℝ)+1 := Nat.lt_floor_add_one x
    obtain ⟨hlo,hhi,_⟩ := hf (e i)
    change x < (f (e i) : ℝ) ∧ (f (e i) : ℝ) < x+4*(N:ℝ)
    constructor
    · have hh : ((k+1 : ℕ) : ℝ) ≤ (f (e i) : ℝ) := by exact_mod_cast hlo
      push_cast at hh
      exact hlt.trans_le hh
    · have hh : (f (e i) : ℝ) < ((k+4*N : ℕ) : ℝ) := by exact_mod_cast hhi
      push_cast at hh
      linarith
  have hupper (r : ℕ) (hr : ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (4 * (N : ℝ)) r) : r ≤ m := by
    let A : Finset ℕ := Finset.Icc 1 m
    have hA : A.card = m := by simp [A, Nat.card_Icc]
    obtain ⟨a,b,hai,hbi,ha,hb,hab⟩ :=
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

theorem fScale_four_zero : fScale 4 0 = 0 :=
  fScale_four_of_le_eighteen 0 (by decide)

/-- The multiple at the open upper endpoint is excluded, even for stride N. -/
theorem open_endpoint_control :
    ((Finset.Ioo 5 25).filter (fun b : ℕ => 5 ∣ b)) = {10,15,20} := by decide

#print axioms pair_sum_ge
#print axioms four_profile
#print axioms occupancy_wall
#print axioms integer_matching
#print axioms fScale_four_of_le_eighteen
#print axioms fScale_four_eighteen
#print axioms fScale_four_zero
#print axioms open_endpoint_control

end Erdos650FourCut

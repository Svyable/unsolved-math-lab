import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
# Two-cut saturation for actual integer multiples

For a finite nonempty set of positive integer strides, each crossing map is
injective.  If two crossing maps cover the full Cartesian products L x M and
M x R, then M has at most one element.  No distance or order assumption on
the two integer cuts is needed.

The extra arithmetic mechanism is maximal-stride divisibility.  A completed
edge between two multiples of a maximal stride must itself have that stride.
This module proves a finite mechanism, not the full Erdos problem 650.
-/

namespace Erdos650.TwoCutSaturation

def crossing (t a : ℤ) : ℤ × ℤ :=
  (t - t % a, t - t % a + a)

theorem crossing_injective (t : ℤ) : Function.Injective (crossing t) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [crossing] at h₁ h₂
  omega

theorem crossing_fst_dvd (t a : ℤ) : a ∣ (crossing t a).1 := by
  refine ⟨t / a, ?_⟩
  have h := Int.emod_add_mul_ediv t a
  dsimp [crossing]
  omega

/-- A positive multiple cannot be smaller than its positive divisor. -/
theorem positive_multiple_eq_of_le {a b : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hdvd : a ∣ b) (hle : b ≤ a) : b = a := by
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    by_contra hn
    have hkn : k ≤ 0 := le_of_not_gt hn
    have hm := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha) hkn
    omega
  have hkle : k ≤ 1 := by
    by_contra hn
    have hkn : 2 ≤ k := by omega
    have hm := mul_le_mul_of_nonneg_left hkn (le_of_lt ha)
    nlinarith
  have hkone : k = 1 := by omega
  simpa only [hkone, mul_one] using hk

/-- Simultaneous Cartesian saturation at two integer cuts collapses the
middle carrier.  All hypotheses concern actual crossing pairs. -/
theorem middle_subsingleton_of_two_cut_saturation
    (D L M R : Finset ℤ) (c d : ℤ) (hD : D.Nonempty)
    (hpos : ∀ a ∈ D, 0 < a)
    (hL : ∀ a ∈ D, (crossing c a).1 ∈ L)
    (hM : ∀ a ∈ D, (crossing d a).1 ∈ M)
    (hR : ∀ a ∈ D, (crossing d a).2 ∈ R)
    (hsatL : ∀ l ∈ L, ∀ m ∈ M,
      ∃ a ∈ D, crossing c a = (l, m))
    (hsatR : ∀ m ∈ M, ∀ r ∈ R,
      ∃ a ∈ D, crossing d a = (m, r)) :
    ∀ y ∈ M, ∀ z ∈ M, y = z := by
  let a : ℤ := D.max' hD
  have hamem : a ∈ D := Finset.max'_mem D hD
  have hmax (b : ℤ) (hb : b ∈ D) : b ≤ a := Finset.le_max' D b hb
  obtain ⟨b, hb, hpair⟩ :=
    hsatL _ (hL a hamem) _ (hM a hamem)
  have hleft := congrArg Prod.fst hpair
  have hright := congrArg Prod.snd hpair
  have hb_eq : b = (crossing d a).1 - (crossing c a).1 := by
    simp only [crossing] at hleft hright ⊢
    omega
  have hdvd : a ∣ b := by
    rw [hb_eq]
    exact dvd_sub (crossing_fst_dvd d a) (crossing_fst_dvd c a)
  have hba : b = a :=
    positive_multiple_eq_of_le (hpos a hamem) (hpos b hb) hdvd (hmax b hb)
  have hseam : (crossing c a).2 = (crossing d a).1 := by
    simp only [crossing] at hb_eq ⊢
    omega
  have upper : ∀ m ∈ M, m ≤ (crossing c a).2 := by
    intro m hm
    obtain ⟨b, hb, hpair⟩ := hsatL _ (hL a hamem) m hm
    have hleft := congrArg Prod.fst hpair
    have hright := congrArg Prod.snd hpair
    have hbmax := hmax b hb
    simp only [crossing] at hleft hright ⊢
    omega
  have lower : ∀ m ∈ M, (crossing d a).1 ≤ m := by
    intro m hm
    obtain ⟨b, hb, hpair⟩ := hsatR m hm _ (hR a hamem)
    have hleft := congrArg Prod.fst hpair
    have hright := congrArg Prod.snd hpair
    have hbmax := hmax b hb
    simp only [crossing] at hleft hright ⊢
    omega
  intro y hy z hz
  apply le_antisymm
  · exact le_trans (upper y hy) (le_trans hseam.le (lower z hz))
  · exact le_trans (upper z hz) (le_trans hseam.le (lower y hy))

theorem middle_card_le_one_of_two_cut_saturation
    (D L M R : Finset ℤ) (c d : ℤ) (hD : D.Nonempty)
    (hpos : ∀ a ∈ D, 0 < a)
    (hL : ∀ a ∈ D, (crossing c a).1 ∈ L)
    (hM : ∀ a ∈ D, (crossing d a).1 ∈ M)
    (hR : ∀ a ∈ D, (crossing d a).2 ∈ R)
    (hsatL : ∀ l ∈ L, ∀ m ∈ M,
      ∃ a ∈ D, crossing c a = (l, m))
    (hsatR : ∀ m ∈ M, ∀ r ∈ R,
      ∃ a ∈ D, crossing d a = (m, r)) :
    M.card ≤ 1 := by
  exact Finset.card_le_one.mpr
    (middle_subsingleton_of_two_cut_saturation
      D L M R c d hD hpos hL hM hR hsatL hsatR)

/-- If the shared middle carrier has at least two marks, the sum of the two
Cartesian injection bounds has an unconditional strict deficit. -/
theorem strict_two_cut_card_bound
    (D L M R : Finset ℤ) (c d : ℤ) (hD : D.Nonempty)
    (hpos : ∀ a ∈ D, 0 < a)
    (hcoverL : ∀ a ∈ D, crossing c a ∈ L.product M)
    (hcoverR : ∀ a ∈ D, crossing d a ∈ M.product R)
    (hM : 1 < M.card) :
    2 * D.card < L.card * M.card + M.card * R.card := by
  have hsubL : D.image (crossing c) ⊆ L.product M := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact hcoverL a ha
  have hsubR : D.image (crossing d) ⊆ M.product R := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact hcoverR a ha
  have hcardL : (D.image (crossing c)).card = D.card :=
    Finset.card_image_of_injective D (crossing_injective c)
  have hcardR : (D.image (crossing d)).card = D.card :=
    Finset.card_image_of_injective D (crossing_injective d)
  have hboundL : D.card ≤ L.card * M.card := by
    simpa only [hcardL, Finset.card_product] using Finset.card_le_card hsubL
  have hboundR : D.card ≤ M.card * R.card := by
    simpa only [hcardR, Finset.card_product] using Finset.card_le_card hsubR
  by_contra h
  have heqL : D.card = L.card * M.card := by omega
  have heqR : D.card = M.card * R.card := by omega
  have himageL : D.image (crossing c) = L.product M := by
    apply Finset.eq_of_subset_of_card_le hsubL
    simpa only [Finset.card_product, hcardL] using heqL.ge
  have himageR : D.image (crossing d) = M.product R := by
    apply Finset.eq_of_subset_of_card_le hsubR
    simpa only [Finset.card_product, hcardR] using heqR.ge
  have hsatL : ∀ l ∈ L, ∀ m ∈ M,
      ∃ a ∈ D, crossing c a = (l, m) := by
    intro l hl m hm
    apply Finset.mem_image.mp
    rw [himageL]
    exact Finset.mem_product.mpr ⟨hl, hm⟩
  have hsatR : ∀ m ∈ M, ∀ r ∈ R,
      ∃ a ∈ D, crossing d a = (m, r) := by
    intro m hm r hr
    apply Finset.mem_image.mp
    rw [himageR]
    exact Finset.mem_product.mpr ⟨hm, hr⟩
  have hsmall := middle_card_le_one_of_two_cut_saturation
    D L M R c d hD hpos
    (fun a ha => (Finset.mem_product.mp (hcoverL a ha)).1)
    (fun a ha => (Finset.mem_product.mp (hcoverR a ha)).1)
    (fun a ha => (Finset.mem_product.mp (hcoverR a ha)).2)
    hsatL hsatR
  omega


/-- Crossing order follows from the spacing between the two cuts. -/
theorem crossing_order {c d a : ℤ} (ha : 0 < a) (hsep : a ≤ d - c) :
    (crossing c a).2 ≤ (crossing d a).1 := by
  have hc₀ := Int.emod_nonneg c (ne_of_gt ha)
  have hc₁ := Int.emod_lt_of_pos c ha
  have hd₀ := Int.emod_nonneg d (ne_of_gt ha)
  have hd₁ := Int.emod_lt_of_pos d ha
  have hc₂ := Int.emod_add_mul_ediv c a
  have hd₂ := Int.emod_add_mul_ediv d a
  change c - c % a + a ≤ d - d % a
  by_contra h
  have hq : d / a ≤ c / a := by
    by_contra hq
    have hq' : c / a + 1 ≤ d / a := by omega
    have hmul := mul_le_mul_of_nonneg_left hq' (le_of_lt ha)
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt ha)
  nlinarith

/-- Adding a full row to an occupied part of a finite rectangle charges
exactly the already occupied marks of that row. -/
theorem card_add_row_le
    (C : Finset (ℤ × ℤ)) (L M : Finset ℤ) (l : ℤ) (hl : l ∈ L)
    (hC : C ⊆ L.product M) :
    C.card + M.card ≤ L.card * M.card +
      (M.filter (fun m => (l, m) ∈ C)).card := by
  let P := M.filter (fun m => (l, m) ∈ C)
  let U := ({l} : Finset ℤ).product M
  have hsub : C ∪ U ⊆ L.product M := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hC hp
    · obtain ⟨hpl, hpm⟩ := Finset.mem_product.mp hp
      have heq : p.1 = l := Finset.mem_singleton.mp hpl
      exact Finset.mem_product.mpr ⟨heq.symm ▸ hl, hpm⟩
  have hinter : C ∩ U = ({l} : Finset ℤ).product P := by
    ext p
    rcases p with ⟨x, y⟩
    simp only [U, P, Finset.mem_inter, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_filter]
    constructor
    · rintro ⟨hc, hx, hy⟩
      exact ⟨hx, hy, by simpa only [hx] using hc⟩
    · rintro ⟨hx, hy, hc⟩
      exact ⟨by simpa only [hx] using hc, hx, hy⟩
  have hU : U.card = M.card := by simp [U]
  have hI : (C ∩ U).card = P.card := by rw [hinter]; simp
  have hcount := Finset.card_union_add_card_inter C U
  rw [hU, hI] at hcount
  have hbound : (C ∪ U).card ≤ L.card * M.card := by
    simpa only [Finset.card_product] using Finset.card_le_card hsub
  change C.card + M.card ≤ L.card * M.card + P.card
  omega

/-- A maximal stride forces at least m-1 missing cells across the two
crossing rectangles, where m is the size of their common middle carrier.
Written without truncated subtraction: 2s + m <= (l+r)m + 1. -/
theorem maximal_stride_row_deficit
    (D L M R : Finset ℤ) (c d : ℤ) (hD : D.Nonempty)
    (hstride : ∀ a ∈ D, 0 < a ∧ a ≤ d - c)
    (hcoverL : ∀ a ∈ D, crossing c a ∈ L.product M)
    (hcoverR : ∀ a ∈ D, crossing d a ∈ M.product R) :
    2 * D.card + M.card ≤ L.card * M.card + R.card * M.card + 1 := by
  let a : ℤ := D.max' hD
  have hamem : a ∈ D := Finset.max'_mem D hD
  have hmax (b : ℤ) (hb : b ∈ D) : b ≤ a := Finset.le_max' D b hb
  let C := D.image (crossing c)
  let E := D.image (fun b => ((crossing d b).2, (crossing d b).1))
  let P := M.filter (fun m => ((crossing c a).1, m) ∈ C)
  let Q := M.filter (fun m => ((crossing d a).2, m) ∈ E)
  have hsubL : C ⊆ L.product M := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    exact hcoverL b hb
  have hsubR : E ⊆ R.product M := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    have hmem := Finset.mem_product.mp (hcoverR b hb)
    exact Finset.mem_product.mpr ⟨hmem.2, hmem.1⟩
  have hinjR : Function.Injective
      (fun b : ℤ => ((crossing d b).2, (crossing d b).1)) := by
    intro b e h
    apply crossing_injective d
    apply Prod.ext
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  have hcardL : C.card = D.card :=
    Finset.card_image_of_injective D (crossing_injective c)
  have hcardR : E.card = D.card :=
    Finset.card_image_of_injective D hinjR
  have hboundL : D.card + M.card ≤ L.card * M.card + P.card := by
    simpa only [hcardL] using
      card_add_row_le C L M (crossing c a).1
        (Finset.mem_product.mp (hcoverL a hamem)).1 hsubL
  have hboundR : D.card + M.card ≤ R.card * M.card + Q.card := by
    simpa only [hcardR] using
      card_add_row_le E R M (crossing d a).2
        (Finset.mem_product.mp (hcoverR a hamem)).2 hsubR
  have hupper : ∀ m ∈ P, m ≤ (crossing c a).2 := by
    intro m hm
    obtain ⟨b, hb, hpair⟩ :=
      Finset.mem_image.mp (Finset.mem_filter.mp hm).2
    have hleft := congrArg Prod.fst hpair
    have hright := congrArg Prod.snd hpair
    have hbmax := hmax b hb
    simp only [crossing] at hleft hright ⊢
    omega
  have hlower : ∀ m ∈ Q, (crossing d a).1 ≤ m := by
    intro m hm
    obtain ⟨b, hb, hpair⟩ :=
      Finset.mem_image.mp (Finset.mem_filter.mp hm).2
    have hright := congrArg Prod.fst hpair
    have hleft := congrArg Prod.snd hpair
    have hbmax := hmax b hb
    simp only [crossing] at hleft hright ⊢
    omega
  have horder := crossing_order (hstride a hamem).1 (hstride a hamem).2
  have hinter : (P ∩ Q).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxP, hxQ⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyP, hyQ⟩ := Finset.mem_inter.mp hy
    have hxU := hupper x hxP
    have hxL := hlower x hxQ
    have hyU := hupper y hyP
    have hyL := hlower y hyQ
    omega
  have hunion : (P ∪ Q).card ≤ M.card := by
    apply Finset.card_le_card
    intro m hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact (Finset.mem_filter.mp hm).1
    · exact (Finset.mem_filter.mp hm).1
  have hcount := Finset.card_union_add_card_inter P Q
  omega

#print axioms crossing_order
#print axioms card_add_row_le
#print axioms maximal_stride_row_deficit


/-- A relaxed Hall profile accepted by the midpoint-inventory and
opposite-corner inequalities of PR 130 at 2b6d02a1108ce898a26bfc9c0df38b37adc6b898,
but excluded by the maximal-row deficit. This is not an actual stride set. -/
theorem midpoint_energy_profile_falsifier :
    let s : ℕ := 15
    let l : ℕ := 5
    let m : ℕ := 3
    let r : ℕ := 5
    let i : ℕ := 1
    let j : ℕ := 2
    let c : ℕ := 15
    l + m + r < s ∧ s ≤ l * m ∧ s ≤ m * r ∧ i + j = m ∧
      2 * s ≤ l * i + j * r + c ∧ s ≤ l * i + c ∧ s ≤ j * r + c ∧
      c ≤ l * r ∧ 4 * c ≤ min l r * (l * r - c) + 6 * m ∧
      ¬ (2 * s + m ≤ l * m + r * m + 1) := by decide

#print axioms midpoint_energy_profile_falsifier

-- The strict middle-size guard is necessary: one stride has one middle mark.
example : crossing 0 1 = (0, 1) ∧ crossing 1 1 = (1, 2) := by decide

#print axioms crossing_injective
#print axioms crossing_fst_dvd
#print axioms positive_multiple_eq_of_le
#print axioms middle_subsingleton_of_two_cut_saturation
#print axioms middle_card_le_one_of_two_cut_saturation
#print axioms strict_two_cut_card_bound

end Erdos650.TwoCutSaturation

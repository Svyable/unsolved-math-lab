import Mathlib

/-!
# Erdős #1103: rigidity of saturated residue patterns (gluing obstruction)

Work in `ZMod q` (think `q = p^2`, `p` an odd prime). A *half-system* is a finset `R` with
`0 ∉ R` and `R ∩ (-R) = ∅`. The residues mod `p^2` of a set with squarefree sums form a
half-system, and the set is *saturated* at `p` when `2 * |R| + 1 = q`.

* `mem_iff_of_saturated`: if `R` is a saturated half-system then `x` can be added (`x ≠ 0` and
  `x + r ≠ 0` for all `r ∈ R`) iff `x ∈ R`. So once a set is saturated at `p`, every later
  term is confined to the set's own residue classes mod `p^2`.
* `eq_zero_of_add_eq`: a saturated half-system has trivial translation stabiliser.
  If `t + R = R` then `t = 0`. (Sum trick: `|R| • t = 0` and `|R|` is a unit.)
* `glue_unique`: if `R` and `S` are saturated half-systems and both `t + S` and `t' + S` sit
  inside `R`, then `t = t'`. So gluing a block that is saturated at `p` by a translation
  forces the shift into **one** residue class mod `p^2`.
-/

namespace Erdos1103Rigidity

variable {q : ℕ} [NeZero q]

/-- `R` is a half-system: `0 ∉ R` and no two elements (equal or not) sum to `0`. -/
def HalfSystem (R : Finset (ZMod q)) : Prop := ∀ r ∈ R, ∀ s ∈ R, r + s ≠ 0

omit [NeZero q] in
theorem zero_notMem {R : Finset (ZMod q)} (hR : HalfSystem R) : (0 : ZMod q) ∉ R := by
  intro h; exact hR 0 h 0 h (by simp)

/-- Saturation covers everything: `R ∪ (-R) ∪ {0} = univ`. -/
theorem cover {R : Finset (ZMod q)} (hR : HalfSystem R) (hsat : 2 * R.card + 1 = q)
    (x : ZMod q) : x = 0 ∨ x ∈ R ∨ -x ∈ R := by
  classical
  by_contra hx
  push Not at hx
  obtain ⟨hx0, hxR, hxR'⟩ := hx
  have hdisj : Disjoint R (R.image (fun r => -r)) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hr'
    exact hR s hs (-s) hr (by ring)
  have hcard : (R.image (fun r => -r)).card = R.card :=
    Finset.card_image_of_injective _ neg_injective
  set U := insert x (insert 0 (R ∪ R.image (fun r => -r))) with hU
  have h0 : (0 : ZMod q) ∉ R ∪ R.image (fun r => -r) := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact hR 0 h 0 h (by simp)
    · obtain ⟨s, hs, hs0⟩ := Finset.mem_image.1 h
      have : s = 0 := neg_eq_zero.1 hs0
      subst this; exact hR 0 hs 0 hs (by simp)
  have hxU : x ∉ insert 0 (R ∪ R.image (fun r => -r)) := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact hx0 h
    · rcases Finset.mem_union.1 h with h | h
      · exact hxR h
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
        exact hxR' (by simpa using hs)
  have hUcard : U.card = q + 1 := by
    rw [hU, Finset.card_insert_of_notMem hxU, Finset.card_insert_of_notMem h0,
      Finset.card_union_of_disjoint hdisj, hcard]
    omega
  have := Finset.card_le_univ U
  rw [ZMod.card] at this
  omega

/-- Once saturated, the admissible new residues are exactly `R`. -/
theorem mem_iff_of_saturated {R : Finset (ZMod q)} (hR : HalfSystem R)
    (hsat : 2 * R.card + 1 = q) (x : ZMod q) :
    (x ≠ 0 ∧ ∀ r ∈ R, x + r ≠ 0) ↔ x ∈ R := by
  constructor
  · rintro ⟨hx0, hxr⟩
    rcases cover hR hsat x with h | h | h
    · exact absurd h hx0
    · exact h
    · exact absurd (by ring) (hxr (-x) h)
  · intro hx
    refine ⟨?_, fun r hr => hR x hx r hr⟩
    rintro rfl; exact hR 0 hx 0 hx (by simp)

omit [NeZero q] in
/-- Trivial stabiliser: if translating a saturated half-system by `t` maps it into itself,
then `t = 0`. -/
theorem eq_zero_of_add_eq {R : Finset (ZMod q)} (hsat : 2 * R.card + 1 = q) (t : ZMod q)
    (ht : R.image (fun r => t + r) = R) : t = 0 := by
  classical
  have hsum : ∑ r ∈ R, (t + r) = ∑ r ∈ R, r := by
    conv_rhs => rw [← ht]
    rw [Finset.sum_image (fun a _ b _ h => add_left_cancel h)]
  rw [Finset.sum_add_distrib, Finset.sum_const, add_eq_right] at hsum
  -- `R.card` is a unit mod `q` because `2 * card ≡ -1`.
  have hu : (2 : ZMod q) * (R.card : ZMod q) = -1 := by
    have : ((2 * R.card + 1 : ℕ) : ZMod q) = 0 := by rw [hsat]; exact ZMod.natCast_self q
    push_cast at this
    linear_combination this
  have : (2 : ZMod q) * ((R.card : ZMod q) * t) = -t := by
    rw [← mul_assoc, hu]; ring
  rw [nsmul_eq_mul] at hsum
  rw [hsum, mul_zero] at this
  exact (neg_eq_zero.1 this.symm)

omit [NeZero q] in
/-- Gluing rigidity: for saturated half-systems `R, S` (same size), at most one translate of
`S` fits inside `R`. -/
theorem glue_unique {R S : Finset (ZMod q)} (hRs : 2 * R.card + 1 = q)
    (hSs : 2 * S.card + 1 = q) {t t' : ZMod q}
    (ht : ∀ s ∈ S, t + s ∈ R) (ht' : ∀ s ∈ S, t' + s ∈ R) : t = t' := by
  classical
  have hc : S.card = R.card := by omega
  have himg : ∀ u : ZMod q, (∀ s ∈ S, u + s ∈ R) → S.image (fun s => u + s) = R := by
    intro u hu
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      exact hu s hs
    · rw [Finset.card_image_of_injective _ (add_right_injective u)]; omega
  have h1 := himg t ht
  have h2 := himg t' ht'
  -- translating R by (t' - t) gives R
  have : R.image (fun r => (t' - t) + r) = R := by
    calc R.image (fun r => (t' - t) + r)
        = (S.image (fun s => t + s)).image (fun r => (t' - t) + r) := by rw [h1]
      _ = S.image (fun s => t' + s) := by
          rw [Finset.image_image]; congr 1; funext s; simp only [Function.comp]; ring
      _ = R := h2
  have := eq_zero_of_add_eq hRs (t' - t) this
  exact (sub_eq_zero.1 this).symm

end Erdos1103Rigidity

#print axioms Erdos1103Rigidity.cover
#print axioms Erdos1103Rigidity.mem_iff_of_saturated
#print axioms Erdos1103Rigidity.eq_zero_of_add_eq
#print axioms Erdos1103Rigidity.glue_unique

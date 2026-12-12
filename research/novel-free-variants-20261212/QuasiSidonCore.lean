import QuasiSidon
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite Sidon-core obstruction for the separated-block mechanism

This module proves a finite extraction bound on the same explicit blockSet used
in QuasiSidon.lean. It does not assert asymptotic prime supply or literature novelty.
-/
namespace NovelVariants.QuasiSidon

open scoped BigOperators

/-- A finite Sidon set, with repeated summands included. -/
def SidonOn (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem sidonOn_mono {S T : Finset ℕ} (hT : SidonOn T) (hST : S ⊆ T) :
    SidonOn S := by
  intro a ha b hb c hc d hd heq
  exact hT a (hST ha) b (hST hb) c (hST hc) d (hST hd) heq

/-- Positive differences of a Sidon subset of a k-term interval are all distinct. -/
theorem sidonOn_range_choose_bound {k : ℕ} (hk : 0 < k) (S : Finset ℕ)
    (hS : S ⊆ Finset.range k) (hSidon : SidonOn S) :
    S.card.choose 2 ≤ k - 1 := by
  let P : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun z => z.1 < z.2)
  let d : ℕ × ℕ → ℕ := fun z => z.2 - z.1
  have hinj : Set.InjOn d (↑P : Set (ℕ × ℕ)) := by
    intro x hx y hy heq
    have hx' : (x.1 ∈ S ∧ x.2 ∈ S) ∧ x.1 < x.2 := by
      simpa only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] using hx
    have hy' : (y.1 ∈ S ∧ y.2 ∈ S) ∧ y.1 < y.2 := by
      simpa only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] using hy
    dsimp only [d] at heq
    have hsum : x.2 + y.1 = y.2 + x.1 := by omega
    rcases hSidon x.2 hx'.1.2 y.1 hy'.1.1 y.2 hy'.1.2 x.1 hx'.1.1 hsum with h | h
    · exact Prod.ext h.2.symm h.1
    · omega
  have hsub : P.image d ⊆ (Finset.range k).erase 0 := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
    have hz' : (z.1 ∈ S ∧ z.2 ∈ S) ∧ z.1 < z.2 := by
      simpa only [P, Finset.mem_filter, Finset.mem_product] using hz
    have hzbound : z.2 < k := Finset.mem_range.mp (hS hz'.1.2)
    apply Finset.mem_erase.mpr
    constructor
    · dsimp only [d]
      omega
    · apply Finset.mem_range.mpr
      dsimp only [d]
      omega
  calc
    S.card.choose 2 = P.card := by simp only [P, Finset.card_product_filter_lt]
    _ = (P.image d).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.range k).erase 0).card := Finset.card_le_card hsub
    _ = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hk), Finset.card_range]

/-- A finite arithmetic progression with an arbitrary positive step. -/
def affineProgression (a p k : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun j => a + j * p)

/-- Affine pullback transfers the Sidon difference obstruction to every block. -/
theorem sidonOn_progression_choose_bound {k a p : ℕ} (hk : 0 < k) (hp : 0 < p)
    (S : Finset ℕ) (hS : S ⊆ affineProgression a p k) (hSidon : SidonOn S) :
    S.card.choose 2 ≤ k - 1 := by
  let f : ℕ → ℕ := fun j => a + j * p
  let C : Finset ℕ := (Finset.range k).filter (fun j => f j ∈ S)
  have hf : Function.Injective f := by
    intro x y h
    dsimp only [f] at h
    exact Nat.mul_right_cancel hp (Nat.add_left_cancel h)
  have himage : C.image f = S := by
    ext n
    constructor
    · intro hn
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
      exact (Finset.mem_filter.mp hj).2
    · intro hn
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hS hn)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hn⟩, rfl⟩
  have hC : SidonOn C := by
    intro x hx y hy u hu v hv heq
    have hxS : f x ∈ S := (Finset.mem_filter.mp hx).2
    have hyS : f y ∈ S := (Finset.mem_filter.mp hy).2
    have huS : f u ∈ S := (Finset.mem_filter.mp hu).2
    have hvS : f v ∈ S := (Finset.mem_filter.mp hv).2
    have hsum : f x + f y = f u + f v := by
      have hm := congrArg (fun n : ℕ => n * p) heq
      simp only [Nat.add_mul] at hm
      dsimp only [f]
      omega
    rcases hSidon (f x) hxS (f y) hyS (f u) huS (f v) hvS hsum with h | h
    · exact Or.inl ⟨hf h.1, hf h.2⟩
    · exact Or.inr ⟨hf h.1, hf h.2⟩
  have hcard : C.card = S.card := by
    calc
      C.card = (C.image f).card := (Finset.card_image_of_injective C hf).symm
      _ = S.card := congrArg Finset.card himage
  rw [← hcard]
  exact sidonOn_range_choose_bound hk C (Finset.filter_subset _ _) hC

/-- A Sidon subset of t short progressions cannot exceed t times the local cap.
This needs no coprimality, address separation, or disjointness hypotheses. -/
theorem sidonOn_union_progressions_bound {t k r : ℕ} (a p : Fin t → ℕ)
    (hk : 0 < k) (hp : ∀ i, 0 < p i) (hr : k - 1 < (r + 1).choose 2)
    (S : Finset ℕ)
    (hS : S ⊆ Finset.univ.biUnion (fun i => affineProgression (a i) (p i) k))
    (hSidon : SidonOn S) :
    S.card ≤ t * r := by
  have hlocal (i : Fin t) :
      (S ∩ affineProgression (a i) (p i) k).card ≤ r := by
    have hc := sidonOn_progression_choose_bound hk (hp i)
      (S ∩ affineProgression (a i) (p i) k) Finset.inter_subset_right
      (sidonOn_mono hSidon Finset.inter_subset_left)
    by_contra hn
    have hu : r + 1 ≤ (S ∩ affineProgression (a i) (p i) k).card := by omega
    have hm := Nat.choose_le_choose 2 hu
    omega
  have hcover :
      S ⊆ Finset.univ.biUnion (fun i => S ∩ affineProgression (a i) (p i) k) := by
    intro n hn
    obtain ⟨i, hi, hni⟩ := Finset.mem_biUnion.mp (hS hn)
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr ⟨hn, hni⟩⟩
  calc
    S.card ≤ (Finset.univ.biUnion
        (fun i => S ∩ affineProgression (a i) (p i) k)).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ i : Fin t, (S ∩ affineProgression (a i) (p i) k).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin t, r := Finset.sum_le_sum (fun i _ => hlocal i)
    _ = t * r := by simp

/-- The deletion obstruction on exactly the set used in the cross-sum theorem. -/
theorem sidon_subset_blockSet_card_le {t k r : ℕ} (b p : Fin t → ℕ)
    (hk : 0 < k) (hp : ∀ i, 0 < p i) (hr : k - 1 < (r + 1).choose 2)
    (S : Finset ℕ) (hS : S ⊆ blockSet k b p) (hSidon : SidonOn S) :
    S.card ≤ t * r := by
  apply sidonOn_union_progressions_bound
    (fun i => 1 + scale k * b i) p hk hp hr S ?_ hSidon
  intro n hn
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (hS hn)
  apply Finset.mem_biUnion.mpr
  refine ⟨z.1, Finset.mem_univ _, ?_⟩
  exact Finset.mem_image.mpr
    ⟨z.2.val, Finset.mem_range.mpr z.2.isLt, rfl⟩

/-- Every Sidon core of the 48-point example has at most 20 points. -/
theorem demo_no_large_sidon_core (S : Finset ℕ)
    (hS : S ⊆ blockSet 12 demoAddresses demoSteps) (hSidon : SidonOn S) :
    S.card ≤ 20 := by
  exact sidon_subset_blockSet_card_le (r := 5) demoAddresses demoSteps
    (by decide) (by decide) (by decide) S hS hSidon

/-- A finite instance of the two mechanisms acting simultaneously. -/
theorem demo_complete_finite_mechanism :
    (blockSet 12 demoAddresses demoSteps).card = 48 ∧
    864 ≤ (sumset (blockSet 12 demoAddresses demoSteps)).card ∧
    ∀ S : Finset ℕ, S ⊆ blockSet 12 demoAddresses demoSteps →
      SidonOn S → S.card ≤ 20 := by
  exact ⟨demo_blockSet_sumset.1, demo_blockSet_sumset.2, demo_no_large_sidon_core⟩

#print axioms sidonOn_range_choose_bound
#print axioms sidonOn_progression_choose_bound
#print axioms sidonOn_union_progressions_bound
#print axioms sidon_subset_blockSet_card_le
#print axioms demo_no_large_sidon_core
#print axioms demo_complete_finite_mechanism

end NovelVariants.QuasiSidon

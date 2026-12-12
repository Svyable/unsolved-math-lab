import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

/-!
# Bundled collision repair for Erdos 708

A repair may coincide with other repairs or unrelated anchors. When each
prime divides at most two inputs, it only needs to differ from its own
collided anchor.

Status: candidate proof awaiting the pinned CI build. Do not report this
file as kernel-checked until that build succeeds. The graph cycle-count
bound is not yet formalized here.
-/

namespace Erdos708

open Finset

/-- Every prime divides at most two distinct inputs. -/
def PrimeRankTwo (A : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (A.filter (fun a => p ∣ a)).card ≤ 2

private theorem support_subset_pair {A : Finset ℕ} (hA : PrimeRankTwo A)
    {p a b : ℕ} (hp : p.Prime) (ha : a ∈ A) (hb : b ∈ A)
    (hpa : p ∣ a) (hpb : p ∣ b) (hab : a ≠ b) :
    A.filter (fun c => p ∣ c) ⊆ {a, b} := by
  intro c hc
  by_contra h
  have hnot : c ≠ a ∧ c ≠ b := by
    simpa only [mem_insert, mem_singleton, not_or] using h
  have hsub : ({a, b, c} : Finset ℕ) ⊆ A.filter (fun d => p ∣ d) := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨ha, hpa⟩
    · exact mem_filter.mpr ⟨hb, hpb⟩
    · exact hc
  have hcard := card_le_card hsub
  have hthree : ({a, b, c} : Finset ℕ).card = 3 := by
    simp [hab, hnot.1.symm, hnot.2.symm]
  have htwo := hA p hp
  omega

private theorem factorization_sum_pair_le {B : Finset ℕ} {p x y : ℕ}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) :
    x.factorization p + y.factorization p ≤ ∑ z ∈ B, z.factorization p := by
  have hsub : ({x, y} : Finset ℕ) ⊆ B := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  calc
    _ = ∑ z ∈ ({x, y} : Finset ℕ), z.factorization p := by simp [hxy]
    _ ≤ ∑ z ∈ B, z.factorization p := sum_le_sum_of_subset hsub

/-- Bundled collision repair implies product coverage.

Each input has a divisible anchor in B. For a collided noncoprime pair,
B contains a multiple of the pair's gcd different from the common anchor.
No injectivity of the anchors or the repair choices is assumed. -/
theorem prod_dvd_of_bundled_repairs
    (A B : Finset ℕ) (hApos : ∀ a ∈ A, a ≠ 0)
    (hBpos : ∀ b ∈ B, b ≠ 0) (hA : PrimeRankTwo A)
    (f : ℕ → ℕ) (hf_mem : ∀ a ∈ A, f a ∈ B)
    (hf_dvd : ∀ a ∈ A, a ∣ f a)
    (repair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.gcd b ≠ 1 → f a = f b →
      ∃ r ∈ B, r ≠ f a ∧ a.gcd b ∣ r) :
    (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  apply (Nat.factorization_prime_le_iff_dvd
    (prod_ne_zero_iff.mpr hApos) (prod_ne_zero_iff.mpr hBpos)).mp
  intro p hp
  rw [Nat.factorization_prod_apply hApos, Nat.factorization_prod_apply hBpos]
  by_cases hex : ∃ a ∈ A, p ∣ a
  · obtain ⟨a, ha, hpa⟩ := hex
    have hfa : a.factorization p ≤ (f a).factorization p :=
      (Nat.factorization_le_iff_dvd (hApos a ha)
        (hBpos (f a) (hf_mem a ha))).mpr (hf_dvd a ha) p
    by_cases hex2 : ∃ b ∈ A, b ≠ a ∧ p ∣ b
    · obtain ⟨b, hb, hba, hpb⟩ := hex2
      have hab := hba.symm
      have hsupp := support_subset_pair hA hp ha hb hpa hpb hab
      have hsum : (∑ c ∈ A, c.factorization p) =
          a.factorization p + b.factorization p := by
        have hsub : ({a, b} : Finset ℕ) ⊆ A := by
          intro c hc
          simp only [mem_insert, mem_singleton] at hc
          rcases hc with rfl | rfl <;> assumption
        calc
          _ = ∑ c ∈ ({a, b} : Finset ℕ), c.factorization p := by
            symm
            apply sum_subset hsub
            intro c hc hnot
            apply Nat.factorization_eq_zero_of_not_dvd
            intro hpc
            exact hnot (hsupp (mem_filter.mpr ⟨hc, hpc⟩))
          _ = _ := by simp [hab]
      rw [hsum]
      have hfb : b.factorization p ≤ (f b).factorization p :=
        (Nat.factorization_le_iff_dvd (hApos b hb)
          (hBpos (f b) (hf_mem b hb))).mpr (hf_dvd b hb) p
      by_cases hcollision : f a = f b
      · have hgcd : a.gcd b ≠ 1 := by
          intro heq
          have hdiv : p ∣ 1 := heq ▸ Nat.dvd_gcd hpa hpb
          exact hp.ne_one (Nat.dvd_one.mp hdiv)
        obtain ⟨r, hr, hne, hdiv⟩ := repair a ha b hb hab hgcd hcollision
        have hgpos : a.gcd b ≠ 0 := by
          intro hz
          exact hApos a ha (Nat.gcd_eq_zero_iff.mp hz).1
        have hgr : (a.gcd b).factorization p ≤ r.factorization p :=
          (Nat.factorization_le_iff_dvd hgpos (hBpos r hr)).mpr hdiv p
        rw [Nat.factorization_gcd (hApos a ha) (hApos b hb)] at hgr
        change min (a.factorization p) (b.factorization p) ≤ r.factorization p at hgr
        have hbound := factorization_sum_pair_le (p := p) (hf_mem a ha) hr hne.symm
        rw [← hcollision] at hfb
        omega
      · exact (Nat.add_le_add hfa hfb).trans
          (factorization_sum_pair_le (hf_mem a ha) (hf_mem b hb) hcollision)
    · have hsum : (∑ c ∈ A, c.factorization p) = a.factorization p := by
        apply sum_eq_single a
        · intro b hb hba
          exact Nat.factorization_eq_zero_of_not_dvd
            (fun hpb => hex2 ⟨b, hb, hba, hpb⟩)
        · exact fun hnot => (hnot ha).elim
      rw [hsum]
      exact hfa.trans (single_le_sum (fun c hc => Nat.zero_le _) (hf_mem a ha))
  · have hz : (∑ a ∈ A, a.factorization p) = 0 := by
      apply sum_eq_zero
      intro a ha
      exact Nat.factorization_eq_zero_of_not_dvd (fun hpa => hex ⟨a, ha, hpa⟩)
    rw [hz]
    exact Nat.zero_le _

/-- If three inputs share a prime, all pair repairs can coincide and fail.
For A={2,4,8}, every anchor is 8 and every repair can be 4. -/
theorem rank_three_deduplication_falsifier :
    (2 : ℕ) ∣ 8 ∧ 4 ∣ 8 ∧
    Nat.gcd 2 4 ∣ 4 ∧ Nat.gcd 2 8 ∣ 4 ∧ Nat.gcd 4 8 ∣ 4 ∧
    4 ≠ 8 ∧ ¬ (2 * 4 * 8 ∣ 8 * 4) := by decide

/-- Reusing a collided pair's own anchor as its repair also fails. -/
theorem own_anchor_falsifier :
    (2 : ℕ) ∣ 4 ∧ Nat.gcd 2 4 ∣ 4 ∧ ¬ (2 * 4 ∣ 4) := by decide

/-- The first positive multiple of a after x. -/
def firstMultiple (x a : ℕ) : ℕ := a * (x / a + 1)

private theorem firstMultiple_spec {x a M : ℕ} (ha : 0 < a) (haM : a ≤ M) :
    x < firstMultiple x a ∧ firstMultiple x a ≤ x + M ∧ a ∣ firstMultiple x a := by
  have hmod := Nat.mod_lt x ha
  have hdecomp := Nat.mod_add_div x a
  have hlo : x < a * (x / a) + a := by omega
  have hhi : a * (x / a) + a ≤ x + M := by omega
  refine ⟨?_, ?_, ⟨x / a + 1, rfl⟩⟩
  · simpa only [firstMultiple, Nat.mul_add, Nat.mul_one] using hlo
  · simpa only [firstMultiple, Nat.mul_add, Nat.mul_one] using hhi

private theorem twice_gcd_le_of_lt {a b M : ℕ} (ha : 0 < a) (hab : a < b)
    (hbM : b ≤ M) : 2 * a.gcd b ≤ M := by
  let g := a.gcd b
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hglea : g ≤ a := Nat.le_of_dvd ha hga
  obtain ⟨k, hk⟩ := hgb
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with hk0 | hk1
    · simp only [hk0, Nat.mul_zero] at hk
      omega
    · simp only [hk1, Nat.mul_one] at hk
      omega
  calc
    2 * a.gcd b = g * 2 := Nat.mul_comm _ _
    _ ≤ g * k := Nat.mul_le_mul_left g hk2
    _ = b := hk.symm
    _ ≤ M := hbM

/-- Two multiples in a long enough interval allow avoiding any one anchor. -/
theorem exists_other_multiple {x g M anchor : ℕ} (hg : 0 < g) (hgM : 2 * g ≤ M) :
    ∃ r, x < r ∧ r ≤ x + M ∧ r ≠ anchor ∧ g ∣ r := by
  let m := firstMultiple x g
  have hm := firstMultiple_spec (x := x) hg (le_refl g)
  change x < m ∧ m ≤ x + g ∧ g ∣ m at hm
  by_cases heq : m = anchor
  · refine ⟨m + g, ?_, ?_, ?_, dvd_add hm.2.2 (dvd_refl g)⟩ <;> omega
  · refine ⟨m, hm.1, ?_, heq, hm.2.2⟩
    omega

/-- Ordered noncoprime pairs whose anchors coincide; each pair is counted once. -/
def collisionPairs (A : Finset ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (A.product A).filter
    (fun e => e.1 < e.2 ∧ e.1.gcd e.2 ≠ 1 ∧ f e.1 = f e.2)

/-- An actual interval product cover, charging one point per collided gcd pair.

The anchor is the first multiple of each input after x. Repairs are chosen
inside the interval and their image is deduplicated before taking the product.
The card bound records the simple pair count, not a count of shared primes. -/
theorem exists_interval_cover_bundled
    (A : Finset ℕ) (x M : ℕ) (hApos : ∀ a ∈ A, 0 < a)
    (hAM : ∀ a ∈ A, a ≤ M) (hA : PrimeRankTwo A) :
    ∃ B : Finset ℕ, B ⊆ Ioc x (x + M) ∧
      (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) ∧
      B.card ≤ (A.image (firstMultiple x)).card +
        (collisionPairs A (firstMultiple x)).card := by
  classical
  let f := firstMultiple x
  let C := collisionPairs A f
  have hanchor : ∀ a ∈ A, x < f a ∧ f a ≤ x + M ∧ a ∣ f a := by
    intro a ha
    exact firstMultiple_spec (hApos a ha) (hAM a ha)
  have hex : ∀ e : {e // e ∈ C},
      ∃ r, x < r ∧ r ≤ x + M ∧ r ≠ f e.val.1 ∧ e.val.1.gcd e.val.2 ∣ r := by
    intro e
    have he : e.val ∈ (A.product A).filter
        (fun e => e.1 < e.2 ∧ e.1.gcd e.2 ≠ 1 ∧ f e.1 = f e.2) := e.property
    have hea := (mem_product.mp (mem_filter.mp he).1).1
    have heb := (mem_product.mp (mem_filter.mp he).1).2
    have hlt := (mem_filter.mp he).2.1
    have hg : 0 < e.val.1.gcd e.val.2 := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact (Nat.ne_of_gt (hApos _ hea)) (Nat.gcd_eq_zero_iff.mp hz).1
    exact exists_other_multiple hg (twice_gcd_le_of_lt (hApos _ hea) hlt (hAM _ heb))
  let r : {e // e ∈ C} → ℕ := fun e => Classical.choose (hex e)
  have hr : ∀ e : {e // e ∈ C},
      x < r e ∧ r e ≤ x + M ∧ r e ≠ f e.val.1 ∧ e.val.1.gcd e.val.2 ∣ r e :=
    fun e => Classical.choose_spec (hex e)
  let B := A.image f ∪ C.attach.image r
  have hBsub : B ⊆ Ioc x (x + M) := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      exact mem_Ioc.mpr ⟨(hanchor a ha).1, (hanchor a ha).2.1⟩
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hz
      exact mem_Ioc.mpr ⟨(hr e).1, (hr e).2.1⟩
  have hBpos : ∀ b ∈ B, b ≠ 0 := by
    intro b hb
    have hxb := (mem_Ioc.mp (hBsub hb)).1
    omega
  have hfB : ∀ a ∈ A, f a ∈ B := by
    intro a ha
    exact mem_union_left _ (mem_image_of_mem f ha)
  have hrepair : ∀ a ∈ A, ∀ b ∈ A,
      a ≠ b → a.gcd b ≠ 1 → f a = f b →
      ∃ z ∈ B, z ≠ f a ∧ a.gcd b ∣ z := by
    intro a ha b hb hab hg hf
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · let e : {e // e ∈ C} := ⟨(a, b),
        mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hlt, hg, hf⟩⟩
      refine ⟨r e, mem_union_right _ (mem_image_of_mem r (mem_attach C e)), ?_, ?_⟩
      · exact (hr e).2.2.1
      · exact (hr e).2.2.2
    · have hg' : b.gcd a ≠ 1 := by simpa [Nat.gcd_comm] using hg
      let e : {e // e ∈ C} := ⟨(b, a),
        mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hgt, hg', hf.symm⟩⟩
      refine ⟨r e, mem_union_right _ (mem_image_of_mem r (mem_attach C e)), ?_, ?_⟩
      · simpa only [e, hf] using (hr e).2.2.1
      · simpa only [e, Nat.gcd_comm b a] using (hr e).2.2.2
  have hcover : (∏ a ∈ A, a) ∣ ∏ b ∈ B, b :=
    prod_dvd_of_bundled_repairs A B (fun a ha => Nat.ne_of_gt (hApos a ha))
      hBpos hA f hfB (fun a ha => (hanchor a ha).2.2) hrepair
  have hcard : B.card ≤ (A.image f).card + C.card := by
    calc
      B.card ≤ (A.image f).card + (C.attach.image r).card := card_union_le _ _
      _ ≤ (A.image f).card + C.card := by
        apply Nat.add_le_add_left
        simpa only [card_attach] using (card_image_le (s := C.attach) (f := r))
  exact ⟨B, hBsub, hcover, hcard⟩

/-- Two repairs can safely be the same point when they pay different primes. -/
theorem repeated_repair_example :
    Nat.gcd 6 10 ∣ 6 ∧ Nat.gcd 6 15 ∣ 6 ∧ Nat.gcd 10 15 ∣ 5 ∧
    (6 : ℕ) ≠ 30 ∧ (5 : ℕ) ≠ 30 ∧ (6 * 10 * 15 : ℕ) ∣ 30 * 6 * 5 := by decide

end Erdos708

#print axioms Erdos708.prod_dvd_of_bundled_repairs
#print axioms Erdos708.rank_three_deduplication_falsifier
#print axioms Erdos708.own_anchor_falsifier

#print axioms Erdos708.exists_other_multiple
#print axioms Erdos708.exists_interval_cover_bundled
#print axioms Erdos708.repeated_repair_example

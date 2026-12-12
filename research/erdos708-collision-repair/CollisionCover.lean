import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-!
# Bundled collision repair for Erdos 708

A repair may coincide with other repairs or unrelated anchors. When each
prime divides at most two inputs, it only needs to differ from its own
collided anchor.

Status: candidate proof awaiting the pinned CI build. Do not report this
file as kernel-checked until that build succeeds. The interval construction
and graph cycle-count bound are not yet formalized here.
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

end Erdos708

#print axioms Erdos708.prod_dvd_of_bundled_repairs
#print axioms Erdos708.rank_three_deduplication_falsifier
#print axioms Erdos708.own_anchor_falsifier

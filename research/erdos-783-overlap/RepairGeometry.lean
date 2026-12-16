import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Incidence

/-!
# Exact geometry of finite coprime overlap repair

Source: the independently derived finite repair argument in this research directory.
Status: Lean candidate; build and axiom audit pending exact-head CI.
The geometric statements concern the product threshold a * b > N.  The separate
incidence module connects that threshold with disjoint sets of multiples using
pairwise coprimality. No analytic estimate or novelty certification is imported here.
-/

open scoped BigOperators

namespace Erdos783

noncomputable section

def harmonic (A : Finset ℕ) : ℝ := ∑ a ∈ A, 1 / (a : ℝ)

def small (N : ℕ) (A : Finset ℕ) : Finset ℕ := A.filter fun a => a ^ 2 ≤ N

def large (N : ℕ) (A : Finset ℕ) : Finset ℕ := A.filter fun a => N < a ^ 2

def separated (N : ℕ) (B : Finset ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, a ≠ b → N < a * b

def pivotRepair (N : ℕ) (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  insert d ((large N A).filter fun b => N < d * b)

def pivotConflicts (N : ℕ) (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (large N A).filter fun b => d * b ≤ N

@[simp] theorem mem_small {N a : ℕ} {A : Finset ℕ} :
    a ∈ small N A ↔ a ∈ A ∧ a ^ 2 ≤ N := Finset.mem_filter

@[simp] theorem mem_large {N a : ℕ} {A : Finset ℕ} :
    a ∈ large N A ↔ a ∈ A ∧ N < a ^ 2 := Finset.mem_filter

theorem small_subset (N : ℕ) (A : Finset ℕ) : small N A ⊆ A :=
  Finset.filter_subset _ _

theorem large_subset (N : ℕ) (A : Finset ℕ) : large N A ⊆ A :=
  Finset.filter_subset _ _

theorem harmonic_nonneg (A : Finset ℕ) : 0 ≤ harmonic A := by
  unfold harmonic
  exact Finset.sum_nonneg fun a _ => by positivity

theorem harmonic_mono {A B : Finset ℕ} (hAB : A ⊆ B) :
    harmonic A ≤ harmonic B := by
  unfold harmonic
  exact Finset.sum_le_sum_of_subset_of_nonneg hAB fun a _ _ => by positivity

theorem harmonic_union {A B : Finset ℕ} (h : Disjoint A B) :
    harmonic (A ∪ B) = harmonic A + harmonic B := by
  exact Finset.sum_union h

theorem harmonic_insert {A : Finset ℕ} {a : ℕ} (ha : a ∉ A) :
    harmonic (insert a A) = 1 / (a : ℝ) + harmonic A := by
  simp [harmonic, ha]

theorem harmonic_erase {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) :
    harmonic (A.erase a) = harmonic A - 1 / (a : ℝ) := by
  have h := harmonic_insert (A := A.erase a) (a := a) (by simp)
  rw [Finset.insert_erase ha] at h
  linarith

theorem small_disjoint_large (N : ℕ) (A : Finset ℕ) :
    Disjoint (small N A) (large N A) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact (not_lt_of_ge (mem_small.mp ha).2) (mem_large.mp hb).2

theorem small_union_large (N : ℕ) (A : Finset ℕ) :
    small N A ∪ large N A = A := by
  ext a
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hs | hl
    · exact small_subset N A hs
    · exact large_subset N A hl
  · intro ha
    by_cases hs : a ^ 2 ≤ N
    · exact Finset.mem_union.mpr (Or.inl (mem_small.mpr ⟨ha, hs⟩))
    · exact Finset.mem_union.mpr
        (Or.inr (mem_large.mpr ⟨ha, Nat.lt_of_not_ge hs⟩))

theorem harmonic_small_add_large (N : ℕ) (A : Finset ℕ) :
    harmonic (small N A) + harmonic (large N A) = harmonic A := by
  rw [← harmonic_union (small_disjoint_large N A), small_union_large]

theorem small_product_le {N a b : ℕ} (ha : a ^ 2 ≤ N) (hb : b ^ 2 ≤ N) :
    a * b ≤ N := by
  rcases le_total a b with h | h
  · exact le_trans (Nat.mul_le_mul_right b h) (by simpa [pow_two] using hb)
  · exact le_trans (Nat.mul_le_mul_left a h) (by simpa [pow_two] using ha)

theorem large_product_gt {N a b : ℕ} (ha : N < a ^ 2) (hb : N < b ^ 2) :
    N < a * b := by
  rcases le_total a b with h | h
  · exact lt_of_lt_of_le (by simpa [pow_two] using ha) (Nat.mul_le_mul_left a h)
  · exact lt_of_lt_of_le (by simpa [pow_two] using hb) (Nat.mul_le_mul_right b h)

theorem large_separated (N : ℕ) (A : Finset ℕ) : separated N (large N A) := by
  intro a ha b hb _
  exact large_product_gt (mem_large.mp ha).2 (mem_large.mp hb).2

/-- Pairwise coprimality turns the product threshold into a literal prohibition
on simultaneous divisibility inside the tested interval. -/
theorem separated_no_common_multiple {N m a b : ℕ} {B : Finset ℕ}
    (hsep : separated N B) (haB : a ∈ B) (hbB : b ∈ B) (hab : a ≠ b)
    (hcop : a.Coprime b) (hm0 : 0 < m) (hmN : m ≤ N)
    (ham : a ∣ m) (hbm : b ∣ m) : False := by
  have hprod : a * b ∣ m := hcop.mul_dvd_of_dvd_of_dvd ham hbm
  have hle : a * b ≤ N := le_trans (Nat.le_of_dvd hm0 hprod) hmN
  exact (not_lt_of_ge hle) (hsep a haB b hbB hab)

theorem separated_filter_divisors_card_le_one {N m : ℕ} {B : Finset ℕ}
    (hsep : separated N B) (hcop : (B : Set ℕ).Pairwise Nat.Coprime)
    (hm0 : 0 < m) (hmN : m ≤ N) :
    (B.filter (· ∣ m)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra hab
  obtain ⟨haB, ham⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbB, hbm⟩ := Finset.mem_filter.mp hb
  exact separated_no_common_multiple hsep haB hbB hab
    (hcop haB hbB hab) hm0 hmN ham hbm

theorem pivotRepair_subset {N d : ℕ} {A : Finset ℕ} (hd : d ∈ A) :
    pivotRepair N A d ⊆ A := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hd
  · exact large_subset N A (Finset.mem_filter.mp ha).1

theorem pivotRepair_separated (N : ℕ) (A : Finset ℕ) (d : ℕ) :
    separated N (pivotRepair N A d) := by
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with rfl | ha
  · rcases Finset.mem_insert.mp hb with rfl | hb
    · exact False.elim (hab rfl)
    · exact (Finset.mem_filter.mp hb).2
  · rcases Finset.mem_insert.mp hb with rfl | hb
    · simpa [Nat.mul_comm] using (Finset.mem_filter.mp ha).2
    · exact large_separated N A a (Finset.mem_filter.mp ha).1
        b (Finset.mem_filter.mp hb).1 hab

theorem large_complement (N : ℕ) (A : Finset ℕ) :
    A \ large N A = small N A := by
  ext a
  constructor
  · intro h
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp h
    refine mem_small.mpr ⟨ha, ?_⟩
    exact le_of_not_gt (fun hl => hn (mem_large.mpr ⟨ha, hl⟩))
  · intro h
    obtain ⟨ha, hs⟩ := mem_small.mp h
    exact Finset.mem_sdiff.mpr ⟨ha, fun hl => (not_lt_of_ge hs) (mem_large.mp hl).2⟩

theorem large_repair_cost (N : ℕ) (A : Finset ℕ) :
    harmonic (A \ large N A) = harmonic (small N A) := by
  rw [large_complement]

theorem pivot_complement {N d : ℕ} {A : Finset ℕ} (hd : d ∈ small N A) :
    A \ pivotRepair N A d = (small N A).erase d ∪ pivotConflicts N A d := by
  ext a
  have hds := (mem_small.mp hd).2
  by_cases had : a = d
  · subst a
    simp [pivotRepair, pivotConflicts, not_lt_of_ge hds]
  · constructor
    · intro h
      obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp h
      by_cases hs : a ^ 2 ≤ N
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_erase.mpr ⟨had, mem_small.mpr ⟨ha, hs⟩⟩))
      · have hl : a ∈ large N A := mem_large.mpr ⟨ha, Nat.lt_of_not_ge hs⟩
        have hp : d * a ≤ N := le_of_not_gt (fun hp => hn
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hl, hp⟩))))
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hl, hp⟩))
    · intro h
      rcases Finset.mem_union.mp h with hs | hc
      · have haS : a ∈ small N A := Finset.mem_of_mem_erase hs
        refine Finset.mem_sdiff.mpr ⟨small_subset N A haS, ?_⟩
        intro hp
        rcases Finset.mem_insert.mp hp with heq | hf
        · exact had heq
        · exact (not_lt_of_ge (mem_small.mp haS).2)
            (mem_large.mp (Finset.mem_filter.mp hf).1).2
      · obtain ⟨hl, hprod⟩ := Finset.mem_filter.mp hc
        refine Finset.mem_sdiff.mpr ⟨large_subset N A hl, ?_⟩
        intro hp
        rcases Finset.mem_insert.mp hp with heq | hf
        · exact had heq
        · exact (not_lt_of_ge hprod) (Finset.mem_filter.mp hf).2

theorem small_erase_disjoint_conflicts (N : ℕ) (A : Finset ℕ) (d : ℕ) :
    Disjoint ((small N A).erase d) (pivotConflicts N A d) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have hs := (mem_small.mp (Finset.mem_of_mem_erase ha)).2
  have hl := (mem_large.mp (Finset.mem_filter.mp hb).1).2
  omega

theorem pivot_repair_cost {N d : ℕ} {A : Finset ℕ} (hd : d ∈ small N A) :
    harmonic (A \ pivotRepair N A d) =
      harmonic (small N A) - 1 / (d : ℝ) + harmonic (pivotConflicts N A d) := by
  rw [pivot_complement hd, harmonic_union (small_erase_disjoint_conflicts N A d),
    harmonic_erase hd]

/-- Every feasible repair lies inside one of the finitely many canonical repairs.
This is the exact threshold geometry, independent of a budget or a sieve estimate. -/
theorem separated_subset_canonical {N : ℕ} {A B : Finset ℕ}
    (hBA : B ⊆ A) (hsep : separated N B) :
    B ⊆ large N A ∨ ∃ d ∈ small N A, B ⊆ pivotRepair N A d := by
  by_cases hs : ∃ d ∈ B, d ^ 2 ≤ N
  · obtain ⟨d, hdB, hdS⟩ := hs
    refine Or.inr ⟨d, mem_small.mpr ⟨hBA hdB, hdS⟩, ?_⟩
    intro b hb
    by_cases hbd : b = d
    · exact Finset.mem_insert.mpr (Or.inl hbd)
    · have hprod := hsep d hdB b hb (Ne.symm hbd)
      have hbL : N < b ^ 2 := by
        by_contra h
        have hbS : b ^ 2 ≤ N := by omega
        exact (not_lt_of_ge (small_product_le hdS hbS)) hprod
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨mem_large.mpr ⟨hBA hb, hbL⟩, hprod⟩))
  · refine Or.inl ?_
    intro b hb
    refine mem_large.mpr ⟨hBA hb, ?_⟩
    by_contra h
    exact hs ⟨b, hb, by omega⟩

theorem deletion_cost_antitone {A B C : Finset ℕ} (hBC : B ⊆ C) :
    harmonic (A \ C) ≤ harmonic (A \ B) := by
  apply harmonic_mono
  intro a ha
  obtain ⟨haA, haC⟩ := Finset.mem_sdiff.mp ha
  exact Finset.mem_sdiff.mpr ⟨haA, fun haB => haC (hBC haB)⟩

/-- Exact optimizer certificate: any repair is at least as expensive as one
canonical repair. Conversely each candidate is feasible by the preceding
subset and separation theorems. -/
theorem canonical_cost_le {N : ℕ} {A B : Finset ℕ}
    (hBA : B ⊆ A) (hsep : separated N B) :
    harmonic (small N A) ≤ harmonic (A \ B) ∨
      ∃ d ∈ small N A, harmonic (small N A) - 1 / (d : ℝ) +
        harmonic (pivotConflicts N A d) ≤ harmonic (A \ B) := by
  rcases separated_subset_canonical hBA hsep with h | ⟨d, hd, h⟩
  · exact Or.inl (by simpa only [large_repair_cost] using deletion_cost_antitone (A := A) h)
  · exact Or.inr ⟨d, hd, by
      simpa only [pivot_repair_cost hd] using deletion_cost_antitone (A := A) h⟩

/-- A fixed retained denominator can charge all its pair intersections to
actual excess multiplicity. This does not assume that the charged family has
disjoint divisibility events. -/
theorem star_incidence_le_overlap {N d : ℕ} {A C : Finset ℕ}
    (hCA : C ⊆ A) (hdA : d ∈ A) (hdC : d ∉ C) :
    (∑ b ∈ C, ((Finset.range N).filter
      (fun k => d ∣ k + 1 ∧ b ∣ k + 1)).card) ≤
      ∑ k ∈ Finset.range N, ((A.filter (· ∣ k + 1)).card - 1) := by
  classical
  have hswap :
      (∑ b ∈ C, ((Finset.range N).filter
        (fun k => d ∣ k + 1 ∧ b ∣ k + 1)).card) =
      ∑ k ∈ Finset.range N,
        ∑ b ∈ C, if d ∣ k + 1 ∧ b ∣ k + 1 then 1 else 0 := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  apply Finset.sum_le_sum
  intro k _
  by_cases hd : d ∣ k + 1
  · have heq : (∑ b ∈ C, if d ∣ k + 1 ∧ b ∣ k + 1 then 1 else 0) =
        (C.filter (· ∣ k + 1)).card := by
      simp only [hd, true_and, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [heq]
    have hsub : insert d (C.filter (· ∣ k + 1)) ⊆ A.filter (· ∣ k + 1) := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact Finset.mem_filter.mpr ⟨hdA, hd⟩
      · obtain ⟨hbC, hbdiv⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨hCA hbC, hbdiv⟩
    have hdn : d ∉ C.filter (· ∣ k + 1) := by simp [hdC]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hdn] at hc
    omega
  · simp [hd]

/-- Actual weighted star budget, obtained by counting its intersections and
then using the elementary half-floor inequality. No averaged model is used. -/
theorem star_weight_le_twice_defect {N d : ℕ} {A C : Finset ℕ}
    (hN : 0 < N) (hpos : ∀ a ∈ A, 0 < a)
    (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hCA : C ⊆ A) (hdA : d ∈ A) (hdC : d ∉ C)
    (hproducts : ∀ b ∈ C, d * b ≤ N) :
    harmonic C * (1 / (d : ℝ)) ≤ 2 * defect N A := by
  classical
  have hcountNat : (∑ b ∈ C, N / (d * b)) ≤
      ∑ k ∈ Finset.range N, (multiplicity A (k + 1) - 1) := by
    calc
      _ = ∑ b ∈ C, ((Finset.range N).filter
          (fun k => d ∣ k + 1 ∧ b ∣ k + 1)).card := by
        apply Finset.sum_congr rfl
        intro b hb
        have hdb : d ≠ b := by
          intro h
          exact hdC (h.symm ▸ hb)
        exact (coprime_pair_intersection_card N d b (hcop hdA (hCA hb) hdb)).symm
      _ ≤ _ := star_incidence_le_overlap hCA hdA hdC
  have hcount : (∑ b ∈ C, ((N / (d * b) : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.range N, ((multiplicity A (k + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast hcountNat
  have hpoint : ∀ b ∈ C,
      (N : ℝ) * (1 / (b : ℝ) * (1 / (d : ℝ))) ≤
        2 * ((N / (d * b) : ℕ) : ℝ) := by
    intro b hb
    have hd : 0 < d := hpos d hdA
    have hb0 : 0 < b := hpos b (hCA hb)
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb0
    have hhalf := half_floor_lower (Nat.mul_pos hd hb0) (hproducts b hb)
    have heq : (N : ℝ) * (1 / (b : ℝ) * (1 / (d : ℝ))) =
        2 * ((N : ℝ) / (2 * (d * b : ℕ))) := by
      push_cast
      field_simp [hdR, hbR]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hhalf (by norm_num)
  have hweight : (N : ℝ) * (harmonic C * (1 / (d : ℝ))) ≤
      2 * ∑ k ∈ Finset.range N, ((multiplicity A (k + 1) - 1 : ℕ) : ℝ) := by
    calc
      _ = ∑ b ∈ C, (N : ℝ) * (1 / (b : ℝ) * (1 / (d : ℝ))) := by
        simp only [harmonic, Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ b ∈ C, 2 * ((N / (d * b) : ℕ) : ℝ) := Finset.sum_le_sum hpoint
      _ = 2 * ∑ b ∈ C, ((N / (d * b) : ℕ) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by norm_num)
  have hscale : (N : ℝ) * (harmonic C * (1 / (d : ℝ))) ≤
      (N : ℝ) * (2 * defect N A) := by
    calc
      _ ≤ _ := hweight
      _ = (N : ℝ) * (2 * defect N A) := by
        rw [← defect_mul N A (Nat.ne_of_gt hN)]
        ring
  exact le_of_mul_le_mul_left hscale (by exact_mod_cast hN : (0 : ℝ) < N)

theorem pivot_conflict_budget {N d : ℕ} {A : Finset ℕ}
    (hN : 0 < N) (hpos : ∀ a ∈ A, 0 < a)
    (hcop : (A : Set ℕ).Pairwise Nat.Coprime) (hd : d ∈ small N A) :
    (1 / (d : ℝ)) * harmonic (pivotConflicts N A d) ≤ 2 * defect N A := by
  have hCA : pivotConflicts N A d ⊆ A := by
    intro b hb
    exact large_subset N A (Finset.mem_filter.mp hb).1
  have hdC : d ∉ pivotConflicts N A d := by
    intro h
    have hlarge := (mem_large.mp (Finset.mem_filter.mp h).1).2
    exact (not_lt_of_ge (mem_small.mp hd).2) hlarge
  have h := star_weight_le_twice_defect hN hpos hcop hCA
    (mem_small.mp hd).1 hdC (fun b hb => (Finset.mem_filter.mp hb).2)
  simpa only [mul_comm] using h

end

end Erdos783

#print axioms Erdos783.large_separated
#print axioms Erdos783.separated_filter_divisors_card_le_one
#print axioms Erdos783.pivotRepair_separated
#print axioms Erdos783.large_repair_cost
#print axioms Erdos783.pivot_repair_cost
#print axioms Erdos783.separated_subset_canonical
#print axioms Erdos783.canonical_cost_le
#print axioms Erdos783.star_incidence_le_overlap
#print axioms Erdos783.star_weight_le_twice_defect
#print axioms Erdos783.pivot_conflict_budget

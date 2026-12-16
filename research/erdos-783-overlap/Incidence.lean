import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Exact overlap incidence counts

Candidate source pending independent exact-head CI. The local execution host
disconnected before returning the first compiler result. Every proposed claim
below is finite; no analytic sieve estimate or unproved asymptotic is assumed.
-/

open scoped BigOperators

namespace Erdos783

/-- Exact cardinality of positive multiples through `N`. -/
theorem positive_multiples_card (N d : ℕ) :
    ((Finset.range N).filter fun k => d ∣ k + 1).card = N / d := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hd : d ∣ N + 1
    · simp [hd, Nat.succ_div_of_dvd hd, ih]
    · simp [hd, Nat.succ_div_of_not_dvd hd, ih]

/-- Coprimality identifies a pair intersection with multiples of the product. -/
theorem coprime_pair_intersection_card (N a b : ℕ) (hab : Nat.Coprime a b) :
    ((Finset.range N).filter fun k => a ∣ k + 1 ∧ b ∣ k + 1).card = N / (a * b) := by
  have heq : ((Finset.range N).filter fun k => a ∣ k + 1 ∧ b ∣ k + 1) =
      (Finset.range N).filter (fun k => a * b ∣ k + 1) := by
    ext k
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨ha, hb⟩
      exact hab.mul_dvd_of_dvd_of_dvd ha hb
    · intro h
      exact ⟨dvd_trans (dvd_mul_right a b) h,
        dvd_trans (dvd_mul_left b a) h⟩
  rw [heq, positive_multiples_card]

/-- If `d ≤ N`, flooring loses at most a factor two. -/
theorem half_floor_lower {N d : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    (N : ℝ) / (2 * d) ≤ ((N / d : ℕ) : ℝ) := by
  have hq : 1 ≤ N / d := Nat.div_pos hdN hd
  have hr : N % d < d := Nat.mod_lt N hd
  have he : d * (N / d) + N % d = N := Nat.div_add_mod N d
  have hmul : d ≤ d * (N / d) := by simpa using Nat.mul_le_mul_left d hq
  have hnat : N ≤ (N / d) * (2 * d) := by nlinarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  apply (div_le_iff₀ (mul_pos (by norm_num) hdR)).2
  exact_mod_cast hnat

/-- Upper bound for the count of multiples, stated over the reals. -/
theorem floor_upper {N d : ℕ} (hd : 0 < d) :
    ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).2
  exact_mod_cast Nat.div_mul_le_self N d

/-- Number of denominators in `A` dividing `m`. -/
def multiplicity (A : Finset ℕ) (m : ℕ) : ℕ := (A.filter (· ∣ m)).card

/-- Normalized excess multiplicity on positive integers through `N`. -/
noncomputable def defect (N : ℕ) (A : Finset ℕ) : ℝ :=
  (∑ k ∈ Finset.range N, ((multiplicity A (k + 1) - 1 : ℕ) : ℝ)) / N

/-- Total number of `j`-fold intersections, counted with multiplicity. -/
def intersectionMoment (N : ℕ) (A : Finset ℕ) (j : ℕ) : ℕ :=
  ∑ U ∈ A.powersetCard j,
    ((Finset.range N).filter fun k => ∀ a ∈ U, a ∣ k + 1).card

/-- Elementary symmetric polynomial of degree `j` in reciprocal denominators. -/
noncomputable def reciprocalMoment (A : Finset ℕ) (j : ℕ) : ℝ :=
  ∑ U ∈ A.powersetCard j, 1 / ∏ a ∈ U, (a : ℝ)

/-- Pointwise pair-minus-triple Bonferroni bound for excess multiplicity. -/
theorem pair_choose_le_excess_add_triple (r : ℕ) :
    r.choose 2 ≤ r - 1 + r.choose 3 := by
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.choose_one_right]
    change r + r.choose 2 ≤ r + (r.choose 2 + r.choose 3)
    omega

private theorem powersetCard_filter_relation {α : Type*} [DecidableEq α]
    (A : Finset α) (P : α → Prop) [DecidablePred P] (j : ℕ) :
    (A.powersetCard j).filter (fun U => ∀ a ∈ U, P a) = (A.filter P).powersetCard j := by
  ext U
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hUA, hj⟩, hP⟩
    exact ⟨fun a ha => Finset.mem_filter.mpr ⟨hUA ha, hP a ha⟩, hj⟩
  · rintro ⟨hUA, hj⟩
    exact ⟨⟨fun a ha => (Finset.mem_filter.mp (hUA ha)).1, hj⟩,
      fun a ha => (Finset.mem_filter.mp (hUA ha)).2⟩

/-- Double-count the actual `j`-fold intersection incidences. -/
theorem intersectionMoment_eq_sum_choose (N : ℕ) (A : Finset ℕ) (j : ℕ) :
    intersectionMoment N A j =
      ∑ k ∈ Finset.range N, (multiplicity A (k + 1)).choose j := by
  classical
  unfold intersectionMoment
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [powersetCard_filter_relation, Finset.card_powersetCard]
  rfl

/-- Pair intersections are paid by actual excess multiplicity and triples. -/
theorem intersection_pair_le_excess_add_triple (N : ℕ) (A : Finset ℕ) :
    intersectionMoment N A 2 ≤
      (∑ k ∈ Finset.range N, (multiplicity A (k + 1) - 1)) +
        intersectionMoment N A 3 := by
  rw [intersectionMoment_eq_sum_choose, intersectionMoment_eq_sum_choose,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => pair_choose_le_excess_add_triple _

/-- Exact normalization of the finite overlap count. -/
theorem defect_mul (N : ℕ) (A : Finset ℕ) (hN : N ≠ 0) :
    defect N A * N =
      ∑ k ∈ Finset.range N, ((multiplicity A (k + 1) - 1 : ℕ) : ℝ) := by
  unfold defect
  exact div_mul_cancel₀ _ (by exact_mod_cast hN)

/-- Defect is nonnegative. -/
theorem defect_nonneg (N : ℕ) (A : Finset ℕ) : 0 ≤ defect N A := by
  unfold defect
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Passing to a subfamily cannot increase excess multiplicity. -/
theorem defect_mono {N : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B) :
    defect N A ≤ defect N B := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Finset.sum_le_sum
  intro k _
  exact_mod_cast Nat.sub_le_sub_right
    (Finset.card_le_card (Finset.filter_subset_filter _ hAB)) 1

private theorem coprime_prod_of_forall (d : ℕ) :
    ∀ V : Finset ℕ, (∀ b ∈ V, Nat.Coprime d b) → Nat.Coprime d (∏ b ∈ V, b) := by
  intro V
  induction V using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty]
    exact Nat.coprime_one_right d
  | @insert b V hb ih =>
    intro h
    rw [Finset.prod_insert hb]
    exact (h b (by simp)).mul_right (ih fun c hc => h c (by simp [hc]))

/-- Pairwise coprimality turns simultaneous divisibility into product divisibility. -/
theorem coprime_product_dvd_iff (U : Finset ℕ) (m : ℕ)
    (hcop : (U : Set ℕ).Pairwise Nat.Coprime) :
    (∏ a ∈ U, a) ∣ m ↔ ∀ a ∈ U, a ∣ m := by
  classical
  constructor
  · intro h a ha
    exact dvd_trans (Finset.dvd_prod_of_mem (fun a : ℕ => a) ha) h
  · intro hall
    have aux : ∀ V : Finset ℕ, (V : Set ℕ).Pairwise Nat.Coprime →
        (∀ a ∈ V, a ∣ m) → (∏ a ∈ V, a) ∣ m := by
      intro V
      induction V using Finset.induction_on with
      | empty => simp
      | @insert a V ha ih =>
        intro hV hdiv
        rw [Finset.prod_insert ha]
        have hcap : Nat.Coprime a (∏ b ∈ V, b) :=
          coprime_prod_of_forall a V fun b hb =>
            hV (by simp) (by simp [hb]) (by rintro rfl; exact ha hb)
        apply hcap.mul_dvd_of_dvd_of_dvd (hdiv a (by simp))
        apply ih
        · intro b hb c hc hbc
          exact hV (by simp [hb]) (by simp [hc]) hbc
        · intro b hb
          exact hdiv b (by simp [hb])
    exact aux U hcop hall

/-- Exact arithmetic identification of every finite intersection moment. -/
theorem intersectionMoment_eq_sum_floor (N : ℕ) (A : Finset ℕ) (j : ℕ)
    (hcop : (A : Set ℕ).Pairwise Nat.Coprime) :
    intersectionMoment N A j = ∑ U ∈ A.powersetCard j, N / ∏ a ∈ U, a := by
  unfold intersectionMoment
  apply Finset.sum_congr rfl
  intro U hU
  have hsub := (Finset.mem_powersetCard.mp hU).1
  have hcopU : (U : Set ℕ).Pairwise Nat.Coprime :=
    fun a ha b hb hab => hcop (hsub ha) (hsub hb) hab
  have heq : ((Finset.range N).filter fun k => ∀ a ∈ U, a ∣ k + 1) =
      (Finset.range N).filter (fun k => (∏ a ∈ U, a) ∣ k + 1) := by
    ext k
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => (coprime_product_dvd_iff U (k + 1) hcopU).symm
  rw [heq, positive_multiples_card]

/-- Lower moment bound when each relevant product lies inside the interval. -/
theorem moment_floor_lower (N : ℕ) (A : Finset ℕ) (j : ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hprod : ∀ U ∈ A.powersetCard j, (∏ a ∈ U, a) ≤ N) :
    (N : ℝ) / 2 * reciprocalMoment A j ≤ (intersectionMoment N A j : ℝ) := by
  rw [intersectionMoment_eq_sum_floor N A j hcop, Nat.cast_sum]
  unfold reciprocalMoment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U hU
  have hp : 0 < ∏ a ∈ U, a :=
    Finset.prod_pos fun a ha => hpos a ((Finset.mem_powersetCard.mp hU).1 ha)
  rw [mul_one_div, div_div]
  simpa only [Nat.cast_prod] using half_floor_lower hp (hprod U hU)

/-- Upper moment bound, requiring only positive coprime denominators. -/
theorem moment_floor_upper (N : ℕ) (A : Finset ℕ) (j : ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime) :
    (intersectionMoment N A j : ℝ) ≤ (N : ℝ) * reciprocalMoment A j := by
  rw [intersectionMoment_eq_sum_floor N A j hcop, Nat.cast_sum]
  unfold reciprocalMoment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U hU
  have hp : 0 < ∏ a ∈ U, a :=
    Finset.prod_pos fun a ha => hpos a ((Finset.mem_powersetCard.mp hU).1 ha)
  rw [mul_one_div]
  simpa only [Nat.cast_prod] using (floor_upper (N := N) hp)

/-- Actual finite arithmetic bridge from reciprocal moments to overlap defect. -/
theorem moment_bonferroni_lower {N : ℕ} (hN : 0 < N) (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hprod : ∀ U ∈ A.powersetCard 2, (∏ a ∈ U, a) ≤ N) :
    reciprocalMoment A 2 / 2 - reciprocalMoment A 3 ≤ defect N A := by
  have hlow := moment_floor_lower N A 2 hpos hcop hprod
  have hupp := moment_floor_upper N A 3 hpos hcop
  have hcount : (intersectionMoment N A 2 : ℝ) ≤
      (∑ k ∈ Finset.range N, ((multiplicity A (k + 1) - 1 : ℕ) : ℝ)) +
        (intersectionMoment N A 3 : ℝ) := by
    exact_mod_cast intersection_pair_le_excess_add_triple N A
  rw [← defect_mul N A (Nat.ne_of_gt hN)] at hcount
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hscale : (N : ℝ) * (reciprocalMoment A 2 / 2) ≤
      (N : ℝ) * (defect N A + reciprocalMoment A 3) := by nlinarith
  have h := le_of_mul_le_mul_left hscale hNR
  linarith

end Erdos783

#print axioms Erdos783.positive_multiples_card
#print axioms Erdos783.coprime_pair_intersection_card
#print axioms Erdos783.half_floor_lower
#print axioms Erdos783.floor_upper
#print axioms Erdos783.pair_choose_le_excess_add_triple
#print axioms Erdos783.intersectionMoment_eq_sum_choose
#print axioms Erdos783.intersection_pair_le_excess_add_triple
#print axioms Erdos783.defect_mul
#print axioms Erdos783.defect_nonneg
#print axioms Erdos783.defect_mono
#print axioms Erdos783.coprime_product_dvd_iff
#print axioms Erdos783.intersectionMoment_eq_sum_floor
#print axioms Erdos783.moment_floor_lower
#print axioms Erdos783.moment_floor_upper
#print axioms Erdos783.moment_bonferroni_lower

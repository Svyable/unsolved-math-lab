import CreditRepair

open scoped BigOperators
namespace Erdos783.Credit

noncomputable section

/-- The demand of a conflict pair, in units of actual excess multiplicity. -/
def pairDemand (N : ℕ) (U : Finset ℕ) : ℝ :=
  ((N : ℝ)+1) * edgeWeight N U / 2

/-- An actual occurrence may fund only pairs of its own divisors.
The same integer's capacity cannot be spent more than once.
This is a sufficient certificate, not an assertion that every graph admits one. -/
structure Allocation (N : ℕ) (A : Finset ℕ) where
  flow : ℕ → Finset ℕ → ℝ
  nonneg : ∀ k ∈ Finset.range N, ∀ U ∈ A.powersetCard 2, 0 ≤ flow k U
  support : ∀ k ∈ Finset.range N, ∀ U ∈ A.powersetCard 2,
    (¬ ∀ a ∈ U, a ∣ k+1) → flow k U = 0
  capacity : ∀ k ∈ Finset.range N,
    (∑ U ∈ A.powersetCard 2, flow k U) ≤ ((multiplicity A (k+1)-1 : ℕ) : ℝ)
  demand : ∀ U ∈ A.powersetCard 2,
    pairDemand N U ≤ ∑ k ∈ Finset.range N, flow k U

/-- Uniform credit at a single integer, with exact conservation. -/
theorem uniform_point (A : Finset ℕ) (m : ℕ) :
    (∑ U ∈ A.powersetCard 2, if ∀ a ∈ U, a ∣ m then
      2 / (multiplicity A m : ℝ) else 0) =
      ((multiplicity A m-1 : ℕ) : ℝ) := by
  classical
  have he : (A.powersetCard 2).filter (fun U => ∀ a ∈ U, a ∣ m) =
      (A.filter (· ∣ m)).powersetCard 2 := by
    ext U
    simp only [Finset.mem_filter,Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub,hcard⟩,hdiv⟩
      exact ⟨fun a ha => Finset.mem_filter.mpr ⟨hsub ha,hdiv a ha⟩,hcard⟩
    · rintro ⟨hsub,hcard⟩
      exact ⟨⟨fun a ha => (Finset.mem_filter.mp (hsub ha)).1,hcard⟩,
        fun a ha => (Finset.mem_filter.mp (hsub ha)).2⟩
  rw [← Finset.sum_filter,he]
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard]
  exact pointwise_credit (multiplicity A m)

/-- Local uniform-credit feasibility implies allocation feasibility. -/
def uniformAllocation (N : ℕ) (A : Finset ℕ) (h : LocalCredit N A) :
    Allocation N A where
  flow := fun k U => if ∀ a ∈ U, a ∣ k+1 then
    2 / (multiplicity A (k+1) : ℝ) else 0
  nonneg := by intro k _ U _; split <;> positivity
  support := by intro k _ U _ hn; simp [hn]
  capacity := by intro k _; exact le_of_eq (uniform_point A (k+1))
  demand := by
    intro U hU
    change pairDemand N U ≤ pairCredit N A U
    unfold pairDemand
    by_cases hp : (∏ a ∈ U,a) ≤ N
    · have hh := h U hU hp
      linarith only [hh]
    · have hh := pairCredit_nonneg N A U
      simp only [edgeWeight,if_neg hp,mul_zero,zero_div]
      exact hh

/-- Complete neighborhoods of pair subfamilies: all actual occurrences
with at least one eligible pair, not an arbitrarily selected subset. -/
def neighborhood (N : ℕ) (T : Finset (Finset ℕ)) : Finset ℕ :=
  (Finset.range N).filter (fun k => ∃ U ∈ T, ∀ a ∈ U, a ∣ k+1)

/-- A real allocation pays every weighted Hall cut. This transfers the
cut viewpoint from the #460 owner ledger, without importing its proof. -/
theorem allocation_cut {N : ℕ} {A : Finset ℕ} (c : Allocation N A)
    (T : Finset (Finset ℕ)) (hT : T ⊆ A.powersetCard 2) :
    (∑ U ∈ T, pairDemand N U) ≤
      ∑ k ∈ neighborhood N T, ((multiplicity A (k+1)-1 : ℕ) : ℝ) := by
  classical
  calc
    _ ≤ ∑ U ∈ T, ∑ k ∈ Finset.range N, c.flow k U :=
      Finset.sum_le_sum fun U hU => c.demand U (hT hU)
    _ = ∑ k ∈ Finset.range N, ∑ U ∈ T, c.flow k U := Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range N, if ∃ U ∈ T, ∀ a ∈ U, a ∣ k+1 then
          ((multiplicity A (k+1)-1 : ℕ) : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases he : ∃ U ∈ T, ∀ a ∈ U, a ∣ k+1
      · rw [if_pos he]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hT
          (fun U hU _ => c.nonneg k hk U hU)).trans (c.capacity k hk)
      · rw [if_neg he]
        have hz : (∑ U ∈ T, c.flow k U)=0 := by
          apply Finset.sum_eq_zero
          intro U hU
          exact c.support k hk U (hT hU) (fun hd => he ⟨U,hU,hd⟩)
        rw [hz]
    _ = _ := by rw [neighborhood,Finset.sum_filter]

/-- Sum the allocation directly. The support restriction is not needed
for this implication, but is essential to meaningful local cut tests. -/
theorem energy_le_of_allocation {N : ℕ} {A : Finset ℕ} (c : Allocation N A) :
    ((N : ℝ)+1)*energy N A ≤
      2*∑ k ∈ Finset.range N, ((multiplicity A (k+1)-1 : ℕ) : ℝ) := by
  have h : (∑ U ∈ A.powersetCard 2, pairDemand N U) ≤
      ∑ k ∈ Finset.range N, ((multiplicity A (k+1)-1 : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ U ∈ A.powersetCard 2, ∑ k ∈ Finset.range N, c.flow k U :=
        Finset.sum_le_sum fun U hU => c.demand U hU
      _ = ∑ k ∈ Finset.range N, ∑ U ∈ A.powersetCard 2, c.flow k U :=
        Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun k hk => c.capacity k hk
  have he : (∑ U ∈ A.powersetCard 2, pairDemand N U) =
      ((N : ℝ)+1)*energy N A/2 := by
    simp only [pairDemand,energy,Finset.sum_div,Finset.mul_sum]
  rw [he] at h
  linarith only [h]

theorem repair_of_allocation {N : ℕ} {A : Finset ℕ} (c : Allocation N A) :
    ∃ B ⊆ A, separated N B ∧
      ((N : ℝ)+1)*harmonic (A\B)^2 ≤
        4*∑ k ∈ Finset.range N, ((multiplicity A (k+1)-1 : ℕ) : ℝ) := by
  obtain ⟨B,hBA,hsep,hgeom⟩ := repair_energy N A
  refine ⟨B,hBA,hsep,?_⟩
  have h := mul_le_mul_of_nonneg_left hgeom (by positivity : 0≤(N:ℝ)+1)
  nlinarith only [h,energy_le_of_allocation c]

#print axioms uniform_point
#print axioms uniformAllocation
#print axioms allocation_cut
#print axioms energy_le_of_allocation
#print axioms repair_of_allocation

end
end Erdos783.Credit

import CreditAllocation
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum

set_option warningAsError true

/-! A nonnegative, half-integer collision allocation. It uses the actual
small divisors outside each pair and retains the integer floor slack.
The certificate requires only strict reciprocal budgets on pair remainders. -/

open scoped BigOperators
namespace Erdos783.CompensatedCredit
open Erdos783.Credit

/-- Twice the local credit for an active pair. Nat subtraction truncates
at zero, so the allocation never uses negative credits. -/
def halfCredit (S U : Finset ℕ) : ℕ := 2 - (S \ U).card

private theorem card_le_sdiff_add (S U : Finset ℕ) :
    S.card ≤ (S \ U).card + U.card := by
  have hs : S ⊆ (S \ U) ∪ U := by
    intro a ha
    by_cases hu : a ∈ U
    · exact Finset.mem_union.mpr (Or.inr hu)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨ha,hu⟩))
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

private theorem pair_card_bound (D S : Finset ℕ) (K : ℕ)
    (h : ∀ U ∈ D.powersetCard 2, halfCredit S U ≤ K) :
    (∑ U ∈ D.powersetCard 2, halfCredit S U) ≤ D.card.choose 2 * K := by
  calc
    _ ≤ ∑ _U ∈ D.powersetCard 2, K := Finset.sum_le_sum h
    _ = _ := by simp [Finset.card_powersetCard]

/-- Local integer capacity. At most one large divisor can occur at a
mark in a pairwise-coprime positive family. This is the only geometric
input needed for the credit bound. -/
theorem halfCredit_capacity (D S : Finset ℕ)
    (hS : S ⊆ D) (hlarge : (D \ S).card ≤ 1) :
    (∑ U ∈ D.powersetCard 2, halfCredit S U) ≤ 2*(D.card-1) := by
  classical
  have hcard := Finset.card_sdiff_of_subset hS
  have hsub := Finset.card_le_card hS
  have hs : D.card ≤ S.card+1 := by omega
  have hmissing (U : Finset ℕ) (hU : U ∈ D.powersetCard 2) :
      D.card ≤ (S \ U).card+3 := by
    have hc := card_le_sdiff_add S U
    have hu := (Finset.mem_powersetCard.mp hU).2
    omega
  by_cases hr : D.card ≤ 2
  · have h := pair_card_bound D S 2 (fun U _ => Nat.sub_le _ _)
    have hc : D.card=0 ∨ D.card=1 ∨ D.card=2 := by omega
    rcases hc with hc|hc|hc <;> rw [hc] at h ⊢ <;> norm_num at h ⊢ <;> omega
  · by_cases h3 : D.card=3
    · have hs2 : 1 < S.card := by omega
      obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hs2
      let U₀ : Finset ℕ := {a,b}
      have h0S : U₀ ⊆ S := by
        intro x hx
        simp only [U₀,Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact ha
        · exact hb
      have h0card : U₀.card=2 := by simp [U₀,hab]
      have h0 : U₀ ∈ D.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨h0S.trans hS,h0card⟩
      let P := D.powersetCard 2
      have hP : U₀ ∈ P := h0
      have hrest : ∀ U ∈ P.erase U₀, halfCredit S U ≤ 1 := by
        intro U hU
        obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hU
        have huCard := (Finset.mem_powersetCard.mp hu).2
        have hnon : 0 < (S \ U).card := by
          by_contra hn
          have hz : (S \ U).card=0 := by omega
          have he := Finset.card_eq_zero.mp hz
          have hUsub : U₀ ⊆ U := by
            intro x hx
            by_contra hxu
            have hmem : x ∈ S \ U := Finset.mem_sdiff.mpr ⟨h0S hx,hxu⟩
            rw [he] at hmem
            exact Finset.notMem_empty x hmem
          have heq : U₀=U := Finset.eq_of_subset_of_card_le hUsub (by omega)
          exact hne heq.symm
        unfold halfCredit
        omega
      have hsize : (P.erase U₀).card=2 := by
        rw [Finset.card_erase_of_mem hP]
        simp [P,h3,Finset.card_powersetCard]
      have htail : (∑ U ∈ P.erase U₀, halfCredit S U) ≤ 2 := by
        calc
          _ ≤ ∑ _U ∈ P.erase U₀, (1:ℕ) := Finset.sum_le_sum hrest
          _ = 2 := by simp [hsize]
      have hhead : halfCredit S U₀ ≤ 2 := Nat.sub_le _ _
      have hsplit : (∑ U ∈ P, halfCredit S U) =
          halfCredit S U₀ + ∑ U ∈ P.erase U₀, halfCredit S U := by
        calc
          _ = ∑ U ∈ insert U₀ (P.erase U₀), halfCredit S U := by
            rw [Finset.insert_erase hP]
          _ = _ := Finset.sum_insert (by simp)
      change (∑ U ∈ P, halfCredit S U) ≤ 2*(D.card-1)
      omega
    · by_cases h4 : D.card=4
      · have h := pair_card_bound D S 1 (by
          intro U hU
          have hm := hmissing U hU
          unfold halfCredit
          omega)
        rw [h4] at h ⊢
        norm_num at h ⊢
        omega
      · have hz : (∑ U ∈ D.powersetCard 2, halfCredit S U)=0 := by
          apply Finset.sum_eq_zero
          intro U hU
          have hm := hmissing U hU
          unfold halfCredit
          omega
        rw [hz]
        exact Nat.zero_le _

def smallDivisors (N : ℕ) (A : Finset ℕ) (m : ℕ) : Finset ℕ :=
  (small N A).filter (· ∣ m)

def halfFlow (N : ℕ) (A : Finset ℕ) (k : ℕ) (U : Finset ℕ) : ℕ :=
  if ∀ a ∈ U, a ∣ k+1 then halfCredit (smallDivisors N A (k+1)) U else 0

/-- At a genuine mark there cannot be two distinct large divisors. -/
theorem active_large_card_le_one {N m : ℕ} {A : Finset ℕ}
    (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hm : 0<m) (hmN : m≤N) :
    ((A.filter (· ∣ m)) \ smallDivisors N A m).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra hne
  obtain ⟨haD,haS⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbD,hbS⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨haA,had⟩ := Finset.mem_filter.mp haD
  obtain ⟨hbA,hbd⟩ := Finset.mem_filter.mp hbD
  have haL : N < a^2 := by
    by_contra! hh
    exact haS (Finset.mem_filter.mpr ⟨mem_small.mpr ⟨haA,hh⟩,had⟩)
  have hbL : N < b^2 := by
    by_contra! hh
    exact hbS (Finset.mem_filter.mpr ⟨mem_small.mpr ⟨hbA,hh⟩,hbd⟩)
  have hprod := (hcop haA hbA hne).mul_dvd_of_dvd_of_dvd had hbd
  exact (not_lt_of_ge ((Nat.le_of_dvd hm hprod).trans hmN))
    (large_product_gt haL hbL)

private theorem active_pairs (A : Finset ℕ) (m : ℕ) :
    (A.powersetCard 2).filter (fun U => ∀ a ∈ U, a ∣ m) =
      (A.filter (· ∣ m)).powersetCard 2 := by
  ext U
  simp only [Finset.mem_filter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub,hcard⟩,hdiv⟩
    exact ⟨fun a ha => Finset.mem_filter.mpr ⟨hsub ha,hdiv a ha⟩,hcard⟩
  · rintro ⟨hsub,hcard⟩
    exact ⟨⟨fun a ha => (Finset.mem_filter.mp (hsub ha)).1,hcard⟩,
      fun a ha => (Finset.mem_filter.mp (hsub ha)).2⟩

theorem halfFlow_capacity {N : ℕ} (A : Finset ℕ) (k : ℕ)
    (hcop : (A : Set ℕ).Pairwise Nat.Coprime) (hk : k ∈ Finset.range N) :
    (∑ U ∈ A.powersetCard 2, halfFlow N A k U) ≤
      2*(multiplicity A (k+1)-1) := by
  have hm : k+1≤N := by have := Finset.mem_range.mp hk; omega
  unfold halfFlow
  rw [← Finset.sum_filter,active_pairs]
  apply halfCredit_capacity
  · intro a ha
    obtain ⟨haS,had⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨small_subset N A haS,had⟩
  · exact active_large_card_le_one hcop (by omega) hm

/-- Remainder budget, strictly weaker than the global small-mass budget. -/
def RemainderBudget (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ U ∈ A.powersetCard 2, (∏ a ∈ U,a)≤N →
    harmonic (small N A \ U)<1

theorem remainderBudget_of_small_mass {N : ℕ} {A : Finset ℕ}
    (hpos : ∀ a ∈ A, 0<a) (hbudget : harmonic (small N A)≤1) :
    RemainderBudget N A := by
  intro U hU hprod
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hU
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
  have ha := hsub (by simp : a∈({a,b}:Finset ℕ))
  have hb := hsub (by simp : b∈({a,b}:Finset ℕ))
  have hpair : a*b≤N := by simpa [hab] using hprod
  have hsmall : a∈small N A ∨ b∈small N A := by
    by_contra hn
    have haL : N<a^2 := by
      by_contra! hh
      exact hn (Or.inl (mem_small.mpr ⟨ha,hh⟩))
    have hbL : N<b^2 := by
      by_contra! hh
      exact hn (Or.inr (mem_small.mpr ⟨hb,hh⟩))
    exact (not_lt_of_ge hpair) (large_product_gt haL hbL)
  obtain ⟨c,hc,hcU⟩ : ∃ c∈small N A, c∈({a,b}:Finset ℕ) := by
    rcases hsmall with h|h
    · exact ⟨a,h,by simp⟩
    · exact ⟨b,h,by simp⟩
  have hss : small N A \ ({a,b}:Finset ℕ) ⊆ (small N A).erase c := by
    intro x hx
    obtain ⟨hxS,hxU⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_erase.mpr ⟨fun he => hxU (he.symm ▸ hcU),hxS⟩
  have hle := harmonic_mono hss
  rw [harmonic_erase hc] at hle
  have hcp : (0:ℝ)<1/(c:ℝ) := by
    have : (0:ℝ)<c := by exact_mod_cast hpos c (small_subset N A hc)
    positivity
  linarith

private theorem common_count (N : ℕ) (U : Finset ℕ)
    (hcop : (U : Set ℕ).Pairwise Nat.Coprime) :
    (∑ k ∈ Finset.range N, if ∀ a∈U, a∣k+1 then (1:ℕ) else 0) =
      N/(∏ a∈U,a) := by
  simp_rw [← coprime_product_dvd_iff U _ hcop]
  rw [← Finset.sum_filter,← Finset.card_eq_sum_ones,positive_multiples_card]

private theorem other_small_eq (N : ℕ) (A U : Finset ℕ) (m : ℕ) :
    smallDivisors N A m \ U = (small N A \ U).filter (· ∣ m) := by
  ext c
  simp only [smallDivisors,Finset.mem_sdiff,Finset.mem_filter]
  tauto

/-- Exact correction count, by adjoining one other small divisor to a
conflicting pair. The floor composition is exact, not an asymptotic. -/
theorem remainder_hits (N : ℕ) (A U : Finset ℕ)
    (hsub : U ⊆ A) (hcop : (A : Set ℕ).Pairwise Nat.Coprime) :
    (∑ k ∈ Finset.range N, if ∀ a∈U,a∣k+1 then
      ((small N A \ U).filter (· ∣ k+1)).card else 0) =
        ∑ c ∈ small N A \ U, (N/(∏ a∈U,a))/c := by
  classical
  let C := small N A \ U
  let d := ∏ a∈U,a
  calc
    _ = ∑ k ∈ Finset.range N, ∑ c ∈ C,
        if (∀ a∈U,a∣k+1) ∧ c∣k+1 then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : ∀ a∈U,a∣k+1
      · rw [if_pos h]
        simp only [h,true_and]
        rw [← Finset.sum_filter]
        exact Finset.card_eq_sum_ones _
      · simp [h]
    _ = ∑ c ∈ C, ∑ k ∈ Finset.range N,
        if (∀ a∈U,a∣k+1) ∧ c∣k+1 then (1:ℕ) else 0 := Finset.sum_comm
    _ = ∑ c ∈ C, (N/d)/c := by
      apply Finset.sum_congr rfl
      intro c hc
      obtain ⟨hcS,hcU⟩ := Finset.mem_sdiff.mp hc
      have hi : insert c U ⊆ A := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact small_subset N A hcS
        · exact hsub hx
      have hci : ((insert c U : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime :=
        fun a ha b hb hab => hcop (hi ha) (hi hb) hab
      have hh := common_count N (insert c U) hci
      simp only [Finset.prod_insert hcU] at hh
      have he : ∀ k : ℕ, ((∀ a∈U,a∣k+1) ∧ c∣k+1) ↔
          ∀ a∈insert c U,a∣k+1 := by
        intro k
        simp [and_comm]
      simp_rw [he]
      rw [hh,Nat.div_div_eq_div_mul,Nat.mul_comm c d]

/-- Exact floor-only lower bound for twice the allocated credit. -/
theorem halfFlow_corrected_lower (N : ℕ) (A U : Finset ℕ)
    (hsub : U ⊆ A) (hcop : (A : Set ℕ).Pairwise Nat.Coprime) :
    2*(N/(∏ a∈U,a)) ≤
      (∑ k∈Finset.range N, halfFlow N A k U) +
        ∑ c∈small N A \ U,(N/(∏ a∈U,a))/c := by
  classical
  have hcopU : (U : Set ℕ).Pairwise Nat.Coprime :=
    fun a ha b hb hab => hcop (hsub ha) (hsub hb) hab
  calc
    _ = ∑ k∈Finset.range N, 2*(if ∀ a∈U,a∣k+1 then (1:ℕ) else 0) := by
      rw [← Finset.mul_sum, common_count N U hcopU]
    _ ≤ ∑ k∈Finset.range N, (halfFlow N A k U +
        if ∀ a∈U,a∣k+1 then ((small N A \ U).filter (· ∣ k+1)).card else 0) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases h : ∀ a∈U,a∣k+1
      · simp only [halfFlow,if_pos h,halfCredit,other_small_eq]
        omega
      · simp [halfFlow,h]
    _ = _ := by rw [Finset.sum_add_distrib,remainder_hits N A U hsub hcop]

/-- Direct integer demand gate; no reciprocal estimate is needed
when the floor correction is already strictly below the main floor. -/
theorem halfFlow_demand_of_floor {N : ℕ} (A U : Finset ℕ)
    (hpos : ∀ a∈A,0<a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hU : U∈A.powersetCard 2) (hprod : (∏ a∈U,a)≤N)
    (hslack : (∑ c∈small N A \ U,(N/(∏ a∈U,a))/c) < N/(∏ a∈U,a)) :
    ((N:ℝ)+1)*edgeWeight N U ≤
      ((∑ k∈Finset.range N, halfFlow N A k U : ℕ):ℝ) := by
  let d := ∏ a∈U,a
  have hsub := (Finset.mem_powersetCard.mp hU).1
  have hd : 0<d := Finset.prod_pos fun a ha => hpos a (hsub ha)
  have hh := halfFlow_corrected_lower N A U hsub hcop
  change 2*(N/d) ≤ (∑ k∈Finset.range N, halfFlow N A k U) +
    ∑ c∈small N A \ U,(N/d)/c at hh
  change (∑ c∈small N A \ U,(N/d)/c) < N/d at hslack
  have hsum : N/d+1 ≤ ∑ k∈Finset.range N, halfFlow N A k U := by omega
  have hupper : N+1 ≤ (N/d+1)*d := by
    have he := Nat.div_add_mod N d
    have hr := Nat.mod_lt N hd
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (N/d) d]
    omega
  have htotal := hupper.trans (Nat.mul_le_mul_right d hsum)
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  simp only [edgeWeight,if_pos hprod,mul_one_div]
  have he : (d:ℝ)=∏ a∈U,(a:ℝ) := by simp only [d,Nat.cast_prod]
  rw [← he]
  apply (div_le_iff₀ hdR).mpr
  exact_mod_cast htotal

theorem halfFlow_demand {N : ℕ} (A U : Finset ℕ)
    (hpos : ∀ a∈A,0<a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hU : U∈A.powersetCard 2) (hprod : (∏ a∈U,a)≤N)
    (hbudget : harmonic (small N A \ U)<1) :
    ((N:ℝ)+1)*edgeWeight N U ≤
      ((∑ k∈Finset.range N, halfFlow N A k U : ℕ):ℝ) := by
  let d := ∏ a∈U,a
  have hsub := (Finset.mem_powersetCard.mp hU).1
  have hd : 0<d := Finset.prod_pos fun a ha => hpos a (hsub ha)
  have hq : 0<N/d := Nat.div_pos hprod hd
  have h := floor_compensation_sum_le_pred (N/d) (small N A \ U) hq
    (fun c hc => hpos c (small_subset N A (Finset.mem_sdiff.mp hc).1)) hbudget
  apply halfFlow_demand_of_floor A U hpos hcop hU hprod
  change (∑ c∈small N A \ U,(N/d)/c) < N/d
  omega

/-- Retain the discrete floor condition rather than its stronger
harmonic sufficient condition. -/
def FloorBudget (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ U∈A.powersetCard 2, (∏ a∈U,a)≤N →
    (∑ c∈small N A \ U,(N/(∏ a∈U,a))/c) < N/(∏ a∈U,a)

theorem floorBudget_of_remainder {N : ℕ} {A : Finset ℕ}
    (hpos : ∀ a∈A,0<a) (hbudget : RemainderBudget N A) :
    FloorBudget N A := by
  intro U hU hprod
  let d := ∏ a∈U,a
  have hsub := (Finset.mem_powersetCard.mp hU).1
  have hd : 0<d := Finset.prod_pos fun a ha => hpos a (hsub ha)
  have hq : 0<N/d := Nat.div_pos hprod hd
  have h := floor_compensation_sum_le_pred (N/d) (small N A \ U) hq
    (fun c hc => hpos c (small_subset N A (Finset.mem_sdiff.mp hc).1))
    (hbudget U hU hprod)
  change (∑ c∈small N A \ U,(N/d)/c) < N/d
  omega

noncomputable def compensatedAllocationOfFloor {N : ℕ} (A : Finset ℕ)
    (hpos : ∀ a∈A,0<a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hbudget : FloorBudget N A) : Allocation N A where
  flow := fun k U => (halfFlow N A k U:ℝ)/2
  nonneg := by intro k _ U _; positivity
  support := by intro k _ U _ h; simp [halfFlow,h]
  capacity := by
    intro k hk
    have hc := halfFlow_capacity A k hcop hk
    have hR : ((∑ U∈A.powersetCard 2, halfFlow N A k U : ℕ):ℝ) ≤
        2*((multiplicity A (k+1)-1:ℕ):ℝ) := by exact_mod_cast hc
    rw [← Finset.sum_div,← Nat.cast_sum]
    linarith
  demand := by
    intro U hU
    by_cases hp : (∏ a∈U,a)≤N
    · have h := halfFlow_demand_of_floor A U hpos hcop hU hp (hbudget U hU hp)
      unfold pairDemand
      rw [← Finset.sum_div,← Nat.cast_sum]
      linarith
    · simp only [pairDemand,edgeWeight,if_neg hp,mul_zero,zero_div]
      exact Finset.sum_nonneg fun k _ => by positivity

noncomputable def compensatedAllocation {N : ℕ} (A : Finset ℕ)
    (hpos : ∀ a∈A,0<a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hbudget : RemainderBudget N A) : Allocation N A :=
  compensatedAllocationOfFloor A hpos hcop (floorBudget_of_remainder hpos hbudget)

/-- Stronger sharp repair from actual floor slack alone. -/
theorem sharp_repair_of_floorBudget {N : ℕ} (A : Finset ℕ)
    (hpos : ∀ a∈A,0<a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hbudget : FloorBudget N A) :
    ∃ B ⊆ A, separated N B ∧
      ((N:ℝ)+1)*harmonic (A\B)^2 ≤
        4*∑ k∈Finset.range N, ((multiplicity A (k+1)-1:ℕ):ℝ) :=
  repair_of_allocation (compensatedAllocationOfFloor A hpos hcop hbudget)

/-- Sharp coefficient four under the strict pair-remainder condition. -/
theorem sharp_repair_of_remainderBudget {N : ℕ} (A : Finset ℕ)
    (hpos : ∀ a∈A,0<a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hbudget : RemainderBudget N A) :
    ∃ B ⊆ A, separated N B ∧
      ((N:ℝ)+1)*harmonic (A\B)^2 ≤
        4*∑ k∈Finset.range N, ((multiplicity A (k+1)-1:ℕ):ℝ) :=
  repair_of_allocation (compensatedAllocation A hpos hcop hbudget)

/-- Full small-mass coefficient-four finite target: no triple cap and
no assumed allocation. The allocation above is constructed. -/
theorem sharp_repair_small_mass {N : ℕ} (A : Finset ℕ)
    (hpos : ∀ a∈A,0<a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hbudget : harmonic (small N A)≤1) :
    ∃ B ⊆ A, separated N B ∧
      ((N:ℝ)+1)*harmonic (A\B)^2 ≤
        4*∑ k∈Finset.range N, ((multiplicity A (k+1)-1:ℕ):ℝ) :=
  sharp_repair_of_remainderBudget A hpos hcop (remainderBudget_of_small_mass hpos hbudget)

/-- Dropping the at-most-one-large condition can overspend the mark. -/
theorem two_large_falsifier :
    (∑ U∈(({2,8,16}:Finset ℕ).powersetCard 2), halfCredit {2} U) = 5 := by
  decide

theorem triple_boundary :
    (∑ U∈(({2,3,5}:Finset ℕ).powersetCard 2), halfCredit {2,3,5} U) = 3 := by
  decide

#print axioms halfCredit_capacity
#print axioms active_large_card_le_one
#print axioms halfFlow_capacity
#print axioms remainderBudget_of_small_mass
#print axioms remainder_hits
#print axioms halfFlow_corrected_lower
#print axioms halfFlow_demand_of_floor
#print axioms halfFlow_demand
#print axioms floorBudget_of_remainder
#print axioms compensatedAllocationOfFloor
#print axioms sharp_repair_of_floorBudget
#print axioms compensatedAllocation
#print axioms sharp_repair_of_remainderBudget
#print axioms sharp_repair_small_mass
#print axioms two_large_falsifier
#print axioms triple_boundary

end Erdos783.CompensatedCredit

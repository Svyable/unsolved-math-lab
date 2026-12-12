import RepairGeometry
import SharpBridges
import WeightMoments

/-! Exact finite collision-credit representation. The asymptotic value problem
is not the target: this is a local, finite repair certificate. -/
open scoped BigOperators
namespace Erdos783.Credit

noncomputable section

/-- Each integer distributes its excess uniformly among its actual unordered
divisor pairs. If there are r≥2 divisors, every pair receives 2/r. -/
def pairCredit (N : ℕ) (A U : Finset ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, if ∀ a ∈ U, a ∣ k+1 then
    2 / (multiplicity A (k+1) : ℝ) else 0

def edgeWeight (N : ℕ) (U : Finset ℕ) : ℝ :=
  if (∏ a ∈ U, a) ≤ N then 1 / ∏ a ∈ U, (a : ℝ) else 0

def energy (N : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ U ∈ A.powersetCard 2, edgeWeight N U

/-- Local certificate on each actual conflict pair. No reciprocal budget
on the whole set or its small part is assumed. -/
def LocalCredit (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ U ∈ A.powersetCard 2, (∏ a ∈ U, a) ≤ N →
    ((N : ℝ)+1) * edgeWeight N U ≤ 2 * pairCredit N A U

private theorem choose_two_twice (r : ℕ) :
    2 * r.choose 2 = r * (r-1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.succ_sub_one]
    cases r with
    | zero => decide
    | succ r =>
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at ih ⊢
      nlinarith only [ih]

theorem pointwise_credit (r : ℕ) :
    (r.choose 2 : ℝ) * (2 / (r : ℝ)) = ((r-1 : ℕ) : ℝ) := by
  by_cases hr : r=0
  · subst r; norm_num
  · have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
    have h : 2 * (r.choose 2 : ℝ) = (r : ℝ) * ((r-1 : ℕ) : ℝ) := by
      exact_mod_cast choose_two_twice r
    calc
      (r.choose 2 : ℝ) * (2 / (r : ℝ)) =
          (2 * (r.choose 2 : ℝ)) / (r : ℝ) := by ring
      _ = ((r : ℝ) * ((r-1 : ℕ) : ℝ)) / (r : ℝ) := by rw [h]
      _ = ((r-1 : ℕ) : ℝ) := by field_simp [hrR]


private theorem pair_filter (A : Finset ℕ) (m : ℕ) :
    (A.powersetCard 2).filter (fun U => ∀ a ∈ U, a ∣ m) =
      (A.filter (· ∣ m)).powersetCard 2 := by
  ext U
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub,hcard⟩,hdiv⟩
    exact ⟨fun a ha => Finset.mem_filter.mpr ⟨hsub ha,hdiv a ha⟩,hcard⟩
  · rintro ⟨hsub,hcard⟩
    exact ⟨⟨fun a ha => (Finset.mem_filter.mp (hsub ha)).1,hcard⟩,
      fun a ha => (Finset.mem_filter.mp (hsub ha)).2⟩

/-- Conservation is exact, including zero and singleton multiplicities.
There is no pairwise coprimality or independence assumption in this identity. -/
theorem credit_conservation (N : ℕ) (A : Finset ℕ) :
    (∑ U ∈ A.powersetCard 2, pairCredit N A U) =
      ∑ k ∈ Finset.range N, ((multiplicity A (k+1)-1 : ℕ) : ℝ) := by
  classical
  unfold pairCredit
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_filter, pair_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  change ((multiplicity A (k+1)).choose 2 : ℝ) *
    (2 / (multiplicity A (k+1) : ℝ)) = _
  exact pointwise_credit _

theorem pairCredit_nonneg (N : ℕ) (A U : Finset ℕ) :
    0 ≤ pairCredit N A U := by
  unfold pairCredit
  apply Finset.sum_nonneg
  intro k _
  split <;> positivity

/-- The certificate gives the exact N+1 conflict-energy bound. -/
theorem energy_le_of_local (N : ℕ) (A : Finset ℕ) (h : LocalCredit N A) :
    ((N : ℝ)+1) * energy N A ≤
      2 * ∑ k ∈ Finset.range N, ((multiplicity A (k+1)-1 : ℕ) : ℝ) := by
  classical
  unfold energy
  rw [Finset.mul_sum, ← credit_conservation N A, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U hU
  by_cases hprod : (∏ a ∈ U, a) ≤ N
  · exact h U hU hprod
  · simp only [edgeWeight, if_neg hprod, mul_zero]
    exact mul_nonneg (by norm_num) (pairCredit_nonneg N A U)

/-- In the absence of triple intersections, the local certificate is automatic
for positive pairwise-coprime moduli, even if their small reciprocal sum exceeds one. -/
theorem local_of_no_triples (N : ℕ) (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0<a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hcap : ∀ k ∈ Finset.range N, multiplicity A (k+1) ≤ 2) :
    LocalCredit N A := by
  classical
  intro U hU hprod
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hU
  have hcopU : (U : Set ℕ).Pairwise Nat.Coprime :=
    fun a ha b hb hab => hcop (hsub ha) (hsub hb) hab
  let d := ∏ a ∈ U, a
  have hd : 0<d := Finset.prod_pos fun a ha => hpos a (hsub ha)
  have hdN : d≤N := hprod
  have hcredit : pairCredit N A U = (N/d : ℕ) := by
    unfold pairCredit
    calc
      _ = ∑ k ∈ Finset.range N, if d ∣ k+1 then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hiff : d ∣ k+1 ↔ ∀ a ∈ U, a ∣ k+1 :=
          coprime_product_dvd_iff U (k+1) hcopU
        by_cases hdiv : d ∣ k+1
        · have hh := hiff.mp hdiv
          have hs : U ⊆ A.filter (· ∣ k+1) :=
            fun a ha => Finset.mem_filter.mpr ⟨hsub ha,hh a ha⟩
          have hle := Finset.card_le_card hs
          rw [hcard] at hle
          have hEq : multiplicity A (k+1)=2 := by
            unfold multiplicity at *
            omega
          simp [hdiv,hh,hEq]
        · have hn := fun hh => hdiv (hiff.mpr hh)
          simp [hdiv,hn]
      _ = (N/d : ℕ) := by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, positive_multiples_card]
  rw [hcredit]
  simp only [edgeWeight, if_pos hprod]
  have hfloor := compensated_pair_floor_bound N d (∅ : Finset ℕ)
    hd hdN (by simp) (by norm_num)
  simp only [Finset.sum_empty, Nat.cast_zero, sub_zero] at hfloor
  rw [mul_one_div]
  simpa only [d, Nat.cast_prod] using hfloor

theorem energy_nonneg (N : ℕ) (A : Finset ℕ) : 0≤energy N A := by
  unfold energy edgeWeight
  apply Finset.sum_nonneg
  intro U _
  split <;> positivity

/-- The exact energy recursion for a newly inserted denominator. -/
theorem energy_insert (N : ℕ) {a : ℕ} {A : Finset ℕ} (ha : a∉A) :
    energy N (insert a A) = energy N A +
      ∑ b ∈ A, if a*b≤N then (1/(a:ℝ))*(1/(b:ℝ)) else 0 := by
  classical
  have hdisj : Disjoint (A.powersetCard 2) ((A.powersetCard 1).image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro U hu hv
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hv
    exact ha ((Finset.mem_powersetCard.mp hu).1 (Finset.mem_insert_self _ _))
  have hsing : A.powersetCard 1 = A.image (fun b => ({b} : Finset ℕ)) := by
    ext U
    constructor
    · intro hu
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hu
      obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp hcard
      exact Finset.mem_image.mpr ⟨b,hsub (by simp),rfl⟩
    · intro hu
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hb,by simp⟩
  unfold energy
  rw [Finset.powersetCard_succ_insert ha 1,Finset.sum_union hdisj]
  congr 1
  rw [Finset.sum_image]
  · rw [hsing,Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro b hb
      have hne : a≠b := fun e => ha (e.symm ▸ hb)
      have hnot : a∉({b}:Finset ℕ) := by simpa only [Finset.mem_singleton] using hne
      simp only [edgeWeight,Finset.prod_insert hnot,Finset.prod_singleton,
        one_div_mul_one_div]
    · intro b _ c _ h
      simpa using h
  · intro U hU V hV he
    have hna : a∉U := fun h => ha ((Finset.mem_powersetCard.mp hU).1 h)
    have hnb : a∉V := fun h => ha ((Finset.mem_powersetCard.mp hV).1 h)
    simpa only [Finset.erase_insert hna,Finset.erase_insert hnb] using
      congrArg (fun W : Finset ℕ => W.erase a) he

/-- A graph-theoretic alternative to optimizing all pivot costs: remove an
isolated largest vertex, or a dominating smallest vertex. The scalar step
from SharpBridges pays either choice, whichever is cheaper. No mass budget. -/
private theorem geometry_aux (N n : ℕ) :
    ∀ A : Finset ℕ, A.card ≤ n →
      ∃ B ⊆ A, separated N B ∧ harmonic (A \ B)^2 ≤ 2*energy N A := by
  classical
  induction n with
  | zero =>
    intro A hA
    have hzero : A=∅ := Finset.card_eq_zero.mp (by omega)
    subst A
    exact ⟨∅,by simp,by simp [separated],by simp [harmonic,energy]⟩
  | succ n ih =>
    intro A hA
    by_cases hne : A.Nonempty
    · let lo := A.min' hne
      let hi := A.max' hne
      have hlo : lo∈A := Finset.min'_mem _ _
      have hhi : hi∈A := Finset.max'_mem _ _
      have lower (x : ℕ) (hx : x∈A) : lo≤x := Finset.min'_le _ _ hx
      have upper (x : ℕ) (hx : x∈A) : x≤hi := Finset.le_max' _ _ hx
      by_cases hdom : lo*hi≤N
      · let C := A.erase lo
        have hcsub : C⊆A := Finset.erase_subset _ _
        have hC : C.card≤n := by
          dsimp [C]; rw [Finset.card_erase_of_mem hlo]; omega
        obtain ⟨B,hB,hsep,hBcost⟩ := ih C hC
        have hna : lo∉C := by simp [C]
        have hinsert : insert lo C=A := Finset.insert_erase hlo
        let w : ℝ := 1/(lo:ℝ)
        let M := harmonic C
        let c := harmonic (C\B)
        have he : energy N A = energy N C + w*M := by
          calc
            _ = energy N (insert lo C) := congrArg (energy N) hinsert.symm
            _ = energy N C + ∑ b ∈ C, if lo*b≤N then w*(1/(b:ℝ)) else 0 :=
              energy_insert N hna
            _ = _ := by
              congr 1
              rw [Finset.sum_congr rfl (fun b hb => if_pos
                ((Nat.mul_le_mul_left lo (upper b (hcsub hb))).trans hdom))]
              simp only [M,harmonic,Finset.mul_sum]
        have hs := threshold_vertex_step M w c (harmonic_nonneg C)
          (by dsimp [w]; positivity) (harmonic_nonneg (C\B))
          (harmonic_mono (Finset.sdiff_subset : C\B⊆C))
        by_cases hkeep : M≤w+c
        · refine ⟨{lo},Finset.singleton_subset_iff.mpr hlo,?_,?_⟩
          · intro x hx y hy hxy
            simp only [Finset.mem_singleton] at hx hy
            exact False.elim (hxy (hx.trans hy.symm))
          · have hcost : A\({lo}:Finset ℕ)=C := by ext x; simp [C,and_comm]
            rw [hcost]
            rw [min_eq_left hkeep] at hs
            change c^2 ≤ 2*energy N C at hBcost
            change M^2 ≤ 2*energy N A
            nlinarith only [hs,hBcost,he]
        · refine ⟨B,hB.trans hcsub,hsep,?_⟩
          have hnot : lo∉C\B := fun h => hna (Finset.mem_sdiff.mp h).1
          have hbnot : lo∉B := fun h => hna (hB h)
          have hcost : A\B=insert lo (C\B) := by
            ext x
            by_cases hx : x=lo
            · subst x; simp [hlo,hbnot]
            · simp [C,hx,and_assoc,and_left_comm,and_comm]
          rw [hcost,harmonic_insert hnot]
          rw [min_eq_right (le_of_lt (lt_of_not_ge hkeep))] at hs
          change c^2 ≤ 2*energy N C at hBcost
          change (w+c)^2 ≤ 2*energy N A
          nlinarith only [hs,hBcost,he]
      · let C := A.erase hi
        have hcsub : C⊆A := Finset.erase_subset _ _
        have hC : C.card≤n := by
          dsimp [C]; rw [Finset.card_erase_of_mem hhi]; omega
        obtain ⟨B,hB,hsep,hBcost⟩ := ih C hC
        have hna : hi∉C := by simp [C]
        have hinsert : insert hi C=A := Finset.insert_erase hhi
        have hiso (b : ℕ) (hb : b∈C) : N<hi*b := by
          have hh : lo*hi ≤ b*hi := Nat.mul_le_mul_right hi (lower b (hcsub hb))
          rw [Nat.mul_comm b hi] at hh
          exact (Nat.lt_of_not_ge hdom).trans_le hh
        have he : energy N A=energy N C := by
          calc
            _ = energy N (insert hi C) := congrArg (energy N) hinsert.symm
            _ = energy N C + ∑ b ∈ C, if hi*b≤N then (1/(hi:ℝ))*(1/(b:ℝ)) else 0 :=
              energy_insert N hna
            _ = _ := by
              rw [Finset.sum_congr rfl (fun b hb => if_neg (not_le_of_gt (hiso b hb)))]
              simp
        refine ⟨insert hi B,?_,?_,?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl|hx
          · exact hhi
          · exact hcsub (hB hx)
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl|hx
          · rcases Finset.mem_insert.mp hy with rfl|hy
            · exact False.elim (hxy rfl)
            · exact hiso y (hB hy)
          · rcases Finset.mem_insert.mp hy with rfl|hy
            · simpa only [Nat.mul_comm] using hiso x (hB hx)
            · exact hsep x hx y hy hxy
        · have hcost : A\insert hi B=C\B := by ext x; simp [C,and_assoc,and_left_comm,and_comm]
          rw [hcost,he]
          exact hBcost
    · have hzero : A=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst A
      exact ⟨∅,by simp,by simp [separated],by simp [harmonic,energy]⟩

theorem repair_energy (N : ℕ) (A : Finset ℕ) :
    ∃ B ⊆ A, separated N B ∧ harmonic (A\B)^2 ≤ 2*energy N A :=
  geometry_aux N A.card A le_rfl

/-- Sharp repair under the new local certificate, on the original interval. -/
theorem repair_of_local_credit (N : ℕ) (A : Finset ℕ) (h : LocalCredit N A) :
    ∃ B ⊆ A, separated N B ∧
      ((N : ℝ)+1)*harmonic (A\B)^2 ≤
        4*∑ k ∈ Finset.range N, ((multiplicity A (k+1)-1 : ℕ) : ℝ) := by
  obtain ⟨B,hsub,hsep,hgeom⟩ := repair_energy N A
  refine ⟨B,hsub,hsep,?_⟩
  have hscale : 0≤(N:ℝ)+1 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hgeom hscale
  have h2 := energy_le_of_local N A h
  nlinarith only [h1,h2]

theorem repair_no_triples (N : ℕ) (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0<a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hcap : ∀ k ∈ Finset.range N, multiplicity A (k+1)≤2) :
    ∃ B ⊆ A, separated N B ∧
      ((N : ℝ)+1)*harmonic (A\B)^2 ≤
        4*∑ k ∈ Finset.range N, ((multiplicity A (k+1)-1 : ℕ) : ℝ) :=
  repair_of_local_credit N A (local_of_no_triples N A hpos hcop hcap)

#print axioms pointwise_credit
#print axioms credit_conservation
#print axioms pairCredit_nonneg
#print axioms energy_le_of_local
#print axioms local_of_no_triples
#print axioms energy_nonneg
#print axioms energy_insert
#print axioms repair_energy
#print axioms repair_of_local_credit
#print axioms repair_no_triples

end
end Erdos783.Credit

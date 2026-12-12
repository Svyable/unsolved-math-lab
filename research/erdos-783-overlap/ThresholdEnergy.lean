import RepairGeometry
import SharpBridges
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

set_option warningAsError true

/-! Weighted threshold repair by isolated/dominating vertex peeling.
The proof works for arbitrary nonnegative weights. The actual divisor
incidence adapter gives the sharp coefficient in the multiplicity-two regime. -/
namespace Erdos783.ThresholdEnergy
open scoped BigOperators

noncomputable def mass (w : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  ∑ a ∈ A, w a

noncomputable def edgeCost (N : ℕ) (w : ℕ → ℝ) (a b : ℕ) : ℝ :=
  if a ≠ b ∧ a*b ≤ N then w a*w b else 0

/-- Every conflicting unordered pair is counted twice, without diagonals. -/
noncomputable def orderedEnergy (N : ℕ) (w : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ A, edgeCost N w a b

private theorem mass_nonneg (w : ℕ → ℝ) (hw : ∀ a, 0 ≤ w a) (A : Finset ℕ) :
    0 ≤ mass w A := Finset.sum_nonneg fun a _ => hw a

private theorem mass_mono (w : ℕ → ℝ) (hw : ∀ a, 0 ≤ w a)
    {A B : Finset ℕ} (h : A ⊆ B) : mass w A ≤ mass w B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun a _ _ => hw a)

private theorem mass_insert (w : ℕ → ℝ) {A : Finset ℕ} {v : ℕ} (hv : v ∉ A) :
    mass w (insert v A) = w v + mass w A := by
  exact Finset.sum_insert hv

theorem edgeCost_comm (N : ℕ) (w : ℕ → ℝ) (a b : ℕ) :
    edgeCost N w a b = edgeCost N w b a := by
  simp only [edgeCost, ne_comm, Nat.mul_comm a b, mul_comm (w a) (w b)]

theorem energy_insert (N : ℕ) (w : ℕ → ℝ) (T : Finset ℕ) (v : ℕ)
    (hv : v ∉ T) :
    orderedEnergy N w (insert v T) =
      orderedEnergy N w T + 2 * ∑ a ∈ T, edgeCost N w v a := by
  have hself : edgeCost N w v v = 0 := by simp [edgeCost]
  have hsym : (∑ a ∈ T, edgeCost N w a v) = ∑ a ∈ T, edgeCost N w v a :=
    Finset.sum_congr rfl fun a _ => edgeCost_comm N w a v
  unfold orderedEnergy
  rw [Finset.sum_insert hv]
  simp only [Finset.sum_insert hv, Finset.sum_add_distrib, hself, zero_add]
  rw [hsym]
  ring

theorem isolated_energy (N : ℕ) (w : ℕ → ℝ) (T : Finset ℕ) (v : ℕ)
    (hv : v ∉ T) (hiso : ∀ a ∈ T, N < v*a) :
    orderedEnergy N w (insert v T) = orderedEnergy N w T := by
  rw [energy_insert N w T v hv]
  have hzero : (∑ a ∈ T, edgeCost N w v a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    simp [edgeCost, not_le_of_gt (hiso a ha)]
  simp [hzero]

theorem dominating_energy (N : ℕ) (w : ℕ → ℝ) (T : Finset ℕ) (v : ℕ)
    (hv : v ∉ T) (hdom : ∀ a ∈ T, v*a ≤ N) :
    orderedEnergy N w (insert v T) =
      orderedEnergy N w T + 2*w v*mass w T := by
  rw [energy_insert N w T v hv]
  have hsum : (∑ a ∈ T, edgeCost N w v a) = w v * mass w T := by
    unfold mass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hne : v ≠ a := by
      intro h
      subst a
      exact hv ha
    simp [edgeCost, hne, hdom a ha]
  rw [hsum]
  ring

/-- Every actual product-threshold graph has a weighted repair whose
squared removed weight is bounded by its ordered conflict energy.
No coprimality, reciprocal budget, or arithmetic incidence is used. -/
theorem weighted_threshold_repair (N : ℕ) (w : ℕ → ℝ)
    (hw : ∀ a, 0 ≤ w a) (A : Finset ℕ) :
    ∃ B : Finset ℕ, B ⊆ A ∧ separated N B ∧
      mass w (A \ B)^2 ≤ orderedEnergy N w A := by
  classical
  refine Finset.strongInductionOn A ?_
  intro A ih
  by_cases hne : A.Nonempty
  · let lo := A.min' hne
    let hi := A.max' hne
    have hlo : lo ∈ A := Finset.min'_mem A hne
    have hhi : hi ∈ A := Finset.max'_mem A hne
    by_cases hprod : lo*hi ≤ N
    · let T := A.erase lo
      have hT : T ⊆ A := Finset.erase_subset lo A
      have hnot : lo ∉ T := by simp [T]
      have hAT : insert lo T = A := Finset.insert_erase hlo
      obtain ⟨B,hB,hsep,hcost⟩ := ih T (Finset.erase_ssubset hlo)
      have hdom : ∀ a ∈ T, lo*a ≤ N := by
        intro a ha
        exact (Nat.mul_le_mul_left lo (Finset.le_max' A a (hT ha))).trans hprod
      have hE : orderedEnergy N w A =
          orderedEnergy N w T + 2*w lo*mass w T := by
        calc
          _ = orderedEnergy N w (insert lo T) := congrArg (orderedEnergy N w) hAT.symm
          _ = _ := dominating_energy N w T lo hnot hdom
      let M := mass w T
      let c := mass w (T \ B)
      have hstep := threshold_vertex_step M (w lo) c
        (mass_nonneg w hw T) (hw lo) (mass_nonneg w hw (T \ B))
        (mass_mono w hw Finset.sdiff_subset)
      have hbound : (min M (w lo+c))^2 ≤ orderedEnergy N w A := by
        calc
          _ ≤ c^2 + 2*w lo*M := hstep
          _ ≤ orderedEnergy N w T + 2*w lo*M := add_le_add_right hcost _
          _ = _ := hE.symm
      by_cases hchoose : M ≤ w lo+c
      · refine ⟨{lo}, Finset.singleton_subset_iff.mpr hlo, ?_, ?_⟩
        · intro x hx y hy hxy
          exact False.elim (hxy ((Finset.mem_singleton.mp hx).trans
            (Finset.mem_singleton.mp hy).symm))
        · have hdel : A \ ({lo} : Finset ℕ) = T := by
            ext x
            simp [T, and_comm]
          rw [hdel]
          simpa only [min_eq_left hchoose] using hbound
      · refine ⟨B,hB.trans hT,hsep,?_⟩
        have hnB : lo ∉ B := fun h => hnot (hB h)
        have hdel : A \ B = insert lo (T \ B) := by
          ext x
          by_cases hx : x=lo
          · subst x
            simp [hlo,hnB]
          · simp [T,hx,Finset.mem_sdiff,Finset.mem_erase]
        have hnD : lo ∉ T \ B := fun h => hnot (Finset.mem_sdiff.mp h).1
        rw [hdel, mass_insert w hnD]
        simpa only [min_eq_right (le_of_not_ge hchoose)] using hbound
    · let T := A.erase hi
      have hT : T ⊆ A := Finset.erase_subset hi A
      have hnot : hi ∉ T := by simp [T]
      have hAT : insert hi T = A := Finset.insert_erase hhi
      obtain ⟨B,hB,hsep,hcost⟩ := ih T (Finset.erase_ssubset hhi)
      have hbase : N < hi*lo := by
        rw [Nat.mul_comm hi lo]
        exact Nat.lt_of_not_ge hprod
      have hiso : ∀ a ∈ T, N < hi*a := by
        intro a ha
        exact hbase.trans_le (Nat.mul_le_mul_left hi (Finset.min'_le A a (hT ha)))
      have hE : orderedEnergy N w A = orderedEnergy N w T := by
        calc
          _ = orderedEnergy N w (insert hi T) := congrArg (orderedEnergy N w) hAT.symm
          _ = _ := isolated_energy N w T hi hnot hiso
      refine ⟨insert hi B, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact hhi
        · exact hT (hB hx)
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl|hx
        · rcases Finset.mem_insert.mp hy with rfl|hy
          · exact False.elim (hxy rfl)
          · exact hiso y (hB hy)
        · rcases Finset.mem_insert.mp hy with rfl|hy
          · rw [Nat.mul_comm x hi]
            exact hiso x (hB hx)
          · exact hsep x hx y hy hxy
      · have hdel : A \ insert hi B = T \ B := by
          ext x
          simp only [T,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
          tauto
        rw [hdel,hE]
        exact hcost
  · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst A
    refine ⟨∅,by simp,by simp [separated],?_⟩
    simp [mass,orderedEnergy]

noncomputable def reciprocalEnergy (N : ℕ) (A : Finset ℕ) : ℝ :=
  orderedEnergy N (fun a => 1/(a:ℝ)) A

theorem reciprocal_threshold_repair (N : ℕ) (A : Finset ℕ) :
    ∃ B : Finset ℕ, B ⊆ A ∧ separated N B ∧
      harmonic (A \ B)^2 ≤ reciprocalEnergy N A := by
  simpa only [mass,harmonic,reciprocalEnergy] using
    weighted_threshold_repair N (fun a => 1/(a:ℝ)) (fun a => by positivity) A

/-- Ordered incidence rather than powersets: the literal mark inventory
retains all simultaneous divisors, with diagonals excluded. -/
def orderedHits (N : ℕ) (A : Finset ℕ) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ A, ∑ k ∈ Finset.range N,
    if a ≠ b ∧ a ∣ k+1 ∧ b ∣ k+1 then 1 else 0

private theorem ordered_at_mark (A : Finset ℕ) (m : ℕ) :
    (∑ a ∈ A, ∑ b ∈ A, if a ≠ b ∧ a ∣ m ∧ b ∣ m then (1:ℕ) else 0) =
      multiplicity A m * (multiplicity A m-1) := by
  let D := A.filter (· ∣ m)
  have hf (a : ℕ) (ha : a ∈ A) :
      (∑ b ∈ A, if a ≠ b ∧ a ∣ m ∧ b ∣ m then (1:ℕ) else 0) =
        if a ∣ m then D.card-1 else 0 := by
    by_cases had : a ∣ m
    · simp only [had,true_and,if_true]
      have he : A.filter (fun b => a ≠ b ∧ b ∣ m) = D.erase a := by
        ext b
        simp only [D,Finset.mem_filter,Finset.mem_erase,ne_comm]
        tauto
      have hmem : a ∈ D := Finset.mem_filter.mpr ⟨ha,had⟩
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, he, Finset.card_erase_of_mem hmem]
    · simp [had]
  calc
    _ = ∑ a ∈ A, if a ∣ m then D.card-1 else 0 := Finset.sum_congr rfl hf
    _ = _ := by
      rw [← Finset.sum_filter]
      change (∑ _a ∈ D, D.card-1) = D.card*(D.card-1)
      simp [nsmul_eq_mul]

theorem orderedHits_eq_degree (N : ℕ) (A : Finset ℕ) :
    orderedHits N A =
      ∑ k ∈ Finset.range N, multiplicity A (k+1)*(multiplicity A (k+1)-1) := by
  unfold orderedHits
  calc
    _ = ∑ a ∈ A, ∑ k ∈ Finset.range N, ∑ b ∈ A,
        if a ≠ b ∧ a ∣ k+1 ∧ b ∣ k+1 then (1:ℕ) else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k ∈ Finset.range N, ∑ a ∈ A, ∑ b ∈ A,
        if a ≠ b ∧ a ∣ k+1 ∧ b ∣ k+1 then (1:ℕ) else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => ordered_at_mark A (k+1)

theorem energy_le_twice_orderedHits (N : ℕ) (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime) :
    ((N:ℝ)+1)*reciprocalEnergy N A ≤ 2*(orderedHits N A : ℝ) := by
  unfold reciprocalEnergy orderedEnergy orderedHits
  simp only [Finset.mul_sum,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro a ha
  apply Finset.sum_le_sum
  intro b hb
  by_cases hab : a ≠ b ∧ a*b ≤ N
  · have hf := compensated_pair_floor_bound N (a*b) (∅ : Finset ℕ)
        (Nat.mul_pos (hpos a ha) (hpos b hb)) hab.2 (by simp) (by simp)
    simp only [Finset.sum_empty,Nat.cast_zero,sub_zero] at hf
    have hc : (∑ k ∈ Finset.range N,
        if a ≠ b ∧ a ∣ k+1 ∧ b ∣ k+1 then (1:ℕ) else 0) = N/(a*b) := by
      simp only [hab.1,true_and]
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      exact coprime_pair_intersection_card N a b (hcop ha hb hab.1)
    have haR : (a:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hpos a ha)
    have hbR : (b:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hpos b hb)
    have he : ((N:ℝ)+1)*edgeCost N (fun x => 1/(x:ℝ)) a b =
        ((N:ℝ)+1)/((a*b:ℕ):ℝ) := by
      simp only [edgeCost,hab,if_true,Nat.cast_mul]
      field_simp [haR,hbR] <;> ring
    rw [he]
    have hcR : (∑ k ∈ Finset.range N,
        (↑(if a ≠ b ∧ a ∣ k+1 ∧ b ∣ k+1 then (1:ℕ) else 0) : ℝ)) =
          (N/(a*b):ℕ) := by exact_mod_cast hc
    rw [← Finset.mul_sum,hcR]
    exact hf
  · simp only [edgeCost,hab,if_false,mul_zero]
    positivity

theorem orderedHits_le_cap (N R : ℕ) (A : Finset ℕ)
    (hcap : ∀ m, 0<m → m≤N → multiplicity A m ≤ R) :
    orderedHits N A ≤ R * ∑ k ∈ Finset.range N, (multiplicity A (k+1)-1) := by
  rw [orderedHits_eq_degree,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  exact Nat.mul_le_mul_right _ (hcap (k+1) (by omega)
    (by have := Finset.mem_range.mp hk; omega))

/-- The maximum actual overlap degree supplies a budget-free bound,
including cases where small-denominator reciprocal mass exceeds one. -/
theorem repair_of_multiplicity_cap (N R : ℕ) (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hcap : ∀ m, 0<m → m≤N → multiplicity A m ≤ R) :
    ∃ B : Finset ℕ, B ⊆ A ∧ separated N B ∧
      ((N:ℝ)+1)*harmonic (A \ B)^2 ≤
        2*(R:ℝ)*∑ k ∈ Finset.range N, ((multiplicity A (k+1)-1:ℕ):ℝ) := by
  obtain ⟨B,hB,hsep,hcost⟩ := reciprocal_threshold_repair N A
  refine ⟨B,hB,hsep,?_⟩
  have hH := energy_le_twice_orderedHits N A hpos hcop
  have hR := orderedHits_le_cap N R A hcap
  have hRR : (orderedHits N A:ℝ) ≤ (R:ℝ)*
      ∑ k ∈ Finset.range N, ((multiplicity A (k+1)-1:ℕ):ℝ) := by exact_mod_cast hR
  calc
    _ ≤ ((N:ℝ)+1)*reciprocalEnergy N A :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ ≤ 2*(orderedHits N A:ℝ) := hH
    _ ≤ _ := by linarith

theorem sharp_repair_no_triple (N : ℕ) (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hcop : (A : Set ℕ).Pairwise Nat.Coprime)
    (hcap : ∀ m, 0<m → m≤N → multiplicity A m ≤ 2) :
    ∃ B : Finset ℕ, B ⊆ A ∧ separated N B ∧
      ((N:ℝ)+1)*harmonic (A \ B)^2 ≤
        4*∑ k ∈ Finset.range N, ((multiplicity A (k+1)-1:ℕ):ℝ) := by
  obtain ⟨B,hB,hsep,hcost⟩ := repair_of_multiplicity_cap N 2 A hpos hcop hcap
  refine ⟨B,hB,hsep,?_⟩
  simpa using hcost

#print axioms edgeCost_comm
#print axioms energy_insert
#print axioms isolated_energy
#print axioms dominating_energy
#print axioms weighted_threshold_repair
#print axioms reciprocal_threshold_repair
#print axioms orderedHits_eq_degree
#print axioms energy_le_twice_orderedHits
#print axioms orderedHits_le_cap
#print axioms repair_of_multiplicity_cap
#print axioms sharp_repair_no_triple
end Erdos783.ThresholdEnergy

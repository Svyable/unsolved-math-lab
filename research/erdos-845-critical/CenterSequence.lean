import Window
import Packing

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Critical.CenterSequence

open Erdos845Critical
open Erdos845Critical.Packing

/-- Centers strictly after t, through t+n inclusive. -/
def centerTail (p t n : Nat) : List Nat :=
  (List.range' (t+1) n).map (actualWindowSum p)

theorem centerTail_succ (p t n : Nat) :
    centerTail p t (n+1) = actualWindowSum p (t+1) :: centerTail p (t+1) n := by
  simp only [centerTail, List.range'_succ, List.map_cons]

theorem centerTail_endpoint (p t n : Nat) :
    endpoint (actualWindowSum p t) (centerTail p t n) = actualWindowSum p (t+n) := by
  induction n generalizing t with
  | zero => simp [centerTail, endpoint]
  | succ n ih =>
    rw [centerTail_succ, endpoint, ih]
    congr 1
    omega

theorem centerTail_steps (p T t n : Nat) (hp : 1 < p) (ho : p % 2 = 1)
    (ht : 0 < t) (hbound : t+n ≤ 2*T) :
    StepsAtMost (4*p*T) (actualWindowSum p t) (centerTail p t n) := by
  induction n generalizing t with
  | zero => simp [centerTail, StepsAtMost]
  | succ n ih =>
    rw [centerTail_succ]
    constructor
    · exact actualWindowSum_step_dyadic p t T hp ho ht (by omega)
    · exact ih (t+1) (by omega) (by omega)

theorem centerTail_mem (p t n c : Nat) (hc : c ∈ centerTail p t n) :
    ∃ u, t < u ∧ u ≤ t+n ∧ c = actualWindowSum p u := by
  simp only [centerTail, List.mem_map] at hc
  obtain ⟨u, hu, he⟩ := hc
  have hb := List.mem_range'_1.mp hu
  exact ⟨u, by omega, by omega, he.symm⟩

/-- The greedy sublist consists of actual windows in the prescribed dyadic interval. -/
def selectedCenters (p T q : Nat) : List Nat :=
  greedy (12*p*T*q) (actualWindowSum p T) (centerTail p T T)

theorem selectedCenters_spec (p T q : Nat) (hp : 1 < p) (ho : p % 2 = 1)
    (hT : 0 < T) (hq : 1 ≤ q) :
    (selectedCenters p T q ≠ []) ∧
    (selectedCenters p T q).Pairwise (fun x y => x + 12*p*T*q ≤ y) ∧
    (∀ c ∈ selectedCenters p T q,
      ∃ t, T ≤ t ∧ t ≤ 2*T ∧ c = actualWindowSum p t) ∧
    T*columnCount p T ≤ (selectedCenters p T q).length * (12*p*T*q + 4*p*T) := by
  have hL : 0 < 12*p*T*q :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hT) (by omega)
  have hs := centerTail_steps p T T T hp ho hT (by omega)
  have hg := actualWindowSum_double_gap p T hp hT
  have hD : actualWindowSum p T + T*columnCount p T ≤
      endpoint (actualWindowSum p T) (centerTail p T T) := by
    rw [centerTail_endpoint, show T+T = 2*T by omega,
      Nat.mul_comm T (columnCount p T)]
    exact hg
  refine ⟨greedy_nonempty (12*p*T*q) (actualWindowSum p T) (centerTail p T T),
    greedy_pairwise (12*p*T*q) (actualWindowSum p T) (centerTail p T T), ?_, ?_⟩
  · intro c hc
    have hsub := greedy_sublist (12*p*T*q) (actualWindowSum p T) (centerTail p T T)
    have hm : c ∈ actualWindowSum p T :: centerTail p T T := hsub.subset hc
    simp only [List.mem_cons] at hm
    rcases hm with he | he
    · exact ⟨T, Nat.le_refl _, by omega, by omega⟩
    · obtain ⟨t, ht, hu, heq⟩ := centerTail_mem p T T c he
      exact ⟨t, by omega, by omega, heq⟩
  · exact greedy_count_budget (12*p*T*q) (4*p*T) (actualWindowSum p T)
      (T*columnCount p T) (centerTail p T T) hL hs hD

/-- Actual arithmetic centers pay the packing budget; no density or distribution hypothesis. -/
theorem actual_center_packing (p T q : Nat) (hp : 1 < p) (ho : p % 2 = 1)
    (hT : 0 < T) (hq : 1 ≤ q) :
    ∃ C : List Nat,
      C ≠ [] ∧
      C.Pairwise (fun x y => x + 12*p*T*q ≤ y) ∧
      (∀ c ∈ C, ∃ t, T ≤ t ∧ t ≤ 2*T ∧ c = actualWindowSum p t) ∧
      T*columnCount p T ≤ 16*p*T*q*C.length := by
  have hs := selectedCenters_spec p T q hp ho hT hq
  refine ⟨selectedCenters p T q, hs.1, hs.2.1, hs.2.2.1, ?_⟩
  have hJ : 4*p*T ≤ 4*p*T*q := by
    simpa using Nat.mul_le_mul_left (4*p*T) hq
  have hcoef : 12*p*T*q+4*p*T ≤ 16*p*T*q := by
    simp only [Nat.mul_assoc] at hJ ⊢
    omega
  have hb := Nat.le_trans hs.2.2.2
    (Nat.mul_le_mul_left (selectedCenters p T q).length hcoef)
  simpa only [Nat.mul_comm (selectedCenters p T q).length (16*p*T*q)] using hb

theorem center_fixture :
    centerTail 3 1 1 = [9] ∧ selectedCenters 3 1 1 = [3] := by decide

#print axioms selectedCenters_spec
#print axioms actual_center_packing
#print axioms center_fixture

end Erdos845Critical.CenterSequence

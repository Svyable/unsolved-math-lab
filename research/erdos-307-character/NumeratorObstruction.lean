import CharacterAlignment
import CofactorBridge

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos307.CofactorBridge

theorem residue_of_add_four_mod (a p : Nat) (hp : 4 ≤ p)
    (hzero : (a + 4) % p = 0) :
    a % p = (p - 4) % p := by
  have hshift : a + p = a + 4 + (p - 4) := by omega
  calc
    a % p = (a + p) % p := by simp
    _ = (a + 4 + (p - 4)) % p := congrArg (fun n => n % p) hshift
    _ = ((a + 4) % p + (p - 4) % p) % p := Nat.add_mod _ _ _
    _ = (p - 4) % p := by rw [hzero]; simp

/-- The cofactor congruence is independent of the multiplier m. -/
theorem forced_support_cofactor (F S : List Nat) (p m : Nat)
    (hp : 4 ≤ p) (hmem : p ∈ F)
    (h : numer (F ++ S) + 4 = m * prod (F ++ S)) :
    ((prod F / p) * prod S) % p = (p - 4) % p := by
  obtain ⟨left, right, hF⟩ := List.append_of_mem hmem
  have hP : prod F = p * prod (left ++ right) := by
    rw [hF, prod_insert]
  have hD : prod F / p = prod (left ++ right) := by
    rw [hP]
    exact Nat.mul_div_cancel_left _ (by omega)
  have hN : numer (left ++ p :: (right ++ S)) + 4 =
      m * prod (left ++ p :: (right ++ S)) := by
    simpa only [hF, List.append_assoc, List.cons_append] using h
  rw [numer_insert, prod_insert] at hN
  have hzero : (prod (left ++ (right ++ S)) + 4) % p = 0 := by
    have hm := congrArg (fun n : Nat => n % p) hN
    simpa [Nat.add_mod, Nat.mul_mod] using hm
  have hc := residue_of_add_four_mod (prod (left ++ (right ++ S))) p hp hzero
  rw [hD]
  simpa only [prod_append, Nat.mul_assoc] using hc

theorem prod_eq_foldr (xs : List Nat) :
    prod xs = xs.foldr (· * ·) 1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a * prod xs = a * xs.foldr (· * ·) 1
    rw [ih]

end Erdos307.CofactorBridge

namespace Erdos307.SupportParity

open Erdos307.CofactorBridge

/-- The optional entries selected by a Boolean coordinate assignment. -/
def selectedList : List Nat → (Nat → Nat) → (Nat → Bool) → List Nat
  | [], _, _ => []
  | i :: is, q, x =>
      if x i then q i :: selectedList is q x else selectedList is q x

theorem prod_selectedList (is : List Nat) (q : Nat → Nat) (x : Nat → Bool) :
    prod (selectedList is q x) = selectedProduct is q x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases hxi : x i = true
    · simp [selectedList, selectedProduct, hxi, prod, ih]
    · simp [selectedList, selectedProduct, hxi, ih]

theorem prod_forcedPrimes : prod forcedPrimes = forcedProduct :=
  (prod_eq_foldr forcedPrimes).trans forced_product_checked.symm

/-- Greedy subsequence recognition; each recursive call removes a large-list entry. -/
def forcedSubsetScan : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a = b then forcedSubsetScan as bs else forcedSubsetScan (a :: as) bs

/-- Successful scanning implies membership inclusion, without any ordering hypothesis. -/
theorem forcedSubsetScan_sound (large : List Nat) :
    ∀ small : List Nat, forcedSubsetScan small large = true →
      ∀ p ∈ small, p ∈ large := by
  induction large with
  | nil =>
    intro small h
    cases small with
    | nil =>
      intro p hp
      cases hp
    | cons a as =>
      change false = true at h
      cases h
  | cons b bs ih =>
    intro small h
    cases small with
    | nil =>
      intro p hp
      cases hp
    | cons a as =>
      by_cases hab : a = b
      · have ht : forcedSubsetScan as bs = true := by
          simpa only [forcedSubsetScan, ite_eq_left hab] using h
        intro p hp
        rcases List.mem_cons.mp hp with hpa | hpas
        · exact List.mem_cons.mpr (Or.inl (hpa.trans hab))
        · exact List.mem_cons.mpr (Or.inr (ih as ht p hpas))
      · have ht : forcedSubsetScan (a :: as) bs = true := by
          simpa only [forcedSubsetScan, ite_eq_right hab] using h
        intro p hp
        exact List.mem_cons.mpr (Or.inr (ih (a :: as) ht p hp))

/-- Two linear Boolean passes: the minimum modulus and subsequence inclusion. -/
def forcedSupportGate : Bool :=
  certificatePrimes.all (fun p => decide (4 ≤ p)) &&
    forcedSubsetScan certificatePrimes forcedPrimes

theorem forced_support_gate_checked : forcedSupportGate = true := by
  decide +kernel

theorem certificate_prime_forced (p : Nat) (hp : p ∈ certificatePrimes) :
    4 ≤ p ∧ p ∈ forcedPrimes := by
  have hgate :
      (certificatePrimes.all (fun p => decide (4 ≤ p)) &&
        forcedSubsetScan certificatePrimes forcedPrimes) = true :=
    forced_support_gate_checked
  have hparts := Bool.and_eq_true_iff.mp hgate
  have hmin := List.all_eq_true.mp hparts.1 p hp
  exact ⟨of_decide_eq_true hmin,
    forcedSubsetScan_sound forcedPrimes certificatePrimes hparts.2 p hp⟩

/-- Every optional subset in the fixed support window fails the numerator
identity for every multiplier. No reciprocal-sum localization is assumed. -/
theorem no_support_multiple (x : Nat → Bool) (m : Nat) :
    numer (forcedPrimes ++ selectedList (List.range 643) optionalAt x) + 4 ≠
      m * prod (forcedPrimes ++ selectedList (List.range 643) optionalAt x) := by
  intro h
  apply no_optional_cofactor_system
  refine ⟨x, ?_⟩
  intro p hp
  obtain ⟨hp4, hpF⟩ := certificate_prime_forced p hp
  have hc := forced_support_cofactor forcedPrimes
    (selectedList (List.range 643) optionalAt x) p m hp4 hpF h
  simpa only [prod_forcedPrimes, prod_selectedList, optionalProduct] using hc

/-- The original slope-two target is an immediate specialization. -/
theorem no_support_numerator (x : Nat → Bool) :
    numer (forcedPrimes ++ selectedList (List.range 643) optionalAt x) + 4 ≠
      2 * prod (forcedPrimes ++ selectedList (List.range 643) optionalAt x) :=
  no_support_multiple x 2

/-- The entire defect-four divisibility relation is excluded in this window. -/
theorem no_support_divisibility (x : Nat → Bool) :
    ¬ prod (forcedPrimes ++ selectedList (List.range 643) optionalAt x) ∣
      numer (forcedPrimes ++ selectedList (List.range 643) optionalAt x) + 4 := by
  intro h
  obtain ⟨m, hm⟩ := h
  apply no_support_multiple x m
  exact hm.trans (Nat.mul_comm _ _)

#print axioms Erdos307.CofactorBridge.residue_of_add_four_mod
#print axioms Erdos307.CofactorBridge.forced_support_cofactor
#print axioms Erdos307.CofactorBridge.prod_eq_foldr
#print axioms prod_selectedList
#print axioms prod_forcedPrimes
#print axioms forced_support_gate_checked
#print axioms certificate_prime_forced
#print axioms no_support_multiple
#print axioms no_support_numerator
#print axioms no_support_divisibility

end Erdos307.SupportParity

-- Outside-window positive control: the defect-four relation has solutions.
example : Erdos307.CofactorBridge.numer [5] + 4 =
    Erdos307.CofactorBridge.prod [5] := by decide

-- Deleting membership from the generic cofactor lemma gives a false conclusion.
example :
    Erdos307.CofactorBridge.numer ([1, 2] ++ [6]) + 4 =
      2 * Erdos307.CofactorBridge.prod ([1, 2] ++ [6]) ∧
    ((Erdos307.CofactorBridge.prod [1, 2] / 5) *
      Erdos307.CofactorBridge.prod [6]) % 5 ≠ (5 - 4) % 5 := by decide

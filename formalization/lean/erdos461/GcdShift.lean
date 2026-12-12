import ResidueBudget

namespace Erdos461

/-- The product over a split coordinate list is the product of its two blocks. -/
theorem coordinateProduct_append (kept changed : List Nat)
    (F : Nat → Nat → Nat) (i : Nat) :
    coordinateProduct (kept ++ changed) F i =
      coordinateProduct kept F i * coordinateProduct changed F i := by
  induction kept with
  | nil => simp [coordinateProduct]
  | cons p ps ih => simp [coordinateProduct, ih, Nat.mul_assoc]

/-- Endpoint congruence at every retained cap preserves the whole retained
product, with the same position index in both windows. -/
theorem retained_gcdProduct_eq (kept : List Nat) (E : Nat → Nat)
    (n m i : Nat)
    (hcongr : ∀ p ∈ kept, n % (p ^ E p) = m % (p ^ E p)) :
    coordinateProduct kept (gcdFactor E n) i =
      coordinateProduct kept (gcdFactor E m) i := by
  induction kept with
  | nil => rfl
  | cons p ps ih =>
    have hp := gcdFactor_eq_of_mod_eq E n m p i (hcongr p (by simp))
    have hps := ih (fun q hq => hcongr q (by simp [hq]))
    simp only [coordinateProduct, hp, hps]

/-- Count actual products of capped prime-power gcd factors in n+1,...,n+t. -/
def gcdThresholdCount (coordinates : List Nat) (E : Nat → Nat)
    (n t threshold : Nat) : Nat :=
  valueThresholdCount (List.range t) (coordinateProduct coordinates (gcdFactor E n)) threshold

/-- Arithmetic endpoint resampling, with no externally supplied baseline.
Congruence preserves the retained coordinates. Every changed prime costs only
ceil(t/p), independent of its exponent and of both endpoint sizes. -/
theorem gcdThresholdCount_resample_le
    (kept changed : List Nat) (E : Nat → Nat) (n m t threshold : Nat)
    (hcongr : ∀ p ∈ kept, n % (p ^ E p) = m % (p ^ E p))
    (hprime : ∀ p ∈ changed, PrimeBlock p) :
    gcdThresholdCount (kept ++ changed) E m t threshold ≤
      gcdThresholdCount (kept ++ changed) E n t threshold + primeWindowBudget changed t ∧
    gcdThresholdCount (kept ++ changed) E n t threshold ≤
      gcdThresholdCount (kept ++ changed) E m t threshold + primeWindowBudget changed t := by
  have hkept (i : Nat) := retained_gcdProduct_eq kept E n m i hcongr
  have h := gcd_threshold_promotion_budget changed E
    (coordinateProduct kept (gcdFactor E n)) n m t threshold hprime
  simpa only [gcdThresholdCount, valueThresholdCount, coordinateProduct_append, ← hkept] using h

/-- The truncated-difference form gives an absolute-displacement estimate by
bounding both orientations. -/
theorem gcdThresholdCount_resample_displacement_le
    (kept changed : List Nat) (E : Nat → Nat) (n m t threshold : Nat)
    (hcongr : ∀ p ∈ kept, n % (p ^ E p) = m % (p ^ E p))
    (hprime : ∀ p ∈ changed, PrimeBlock p) :
    gcdThresholdCount (kept ++ changed) E m t threshold -
        gcdThresholdCount (kept ++ changed) E n t threshold ≤ primeWindowBudget changed t ∧
    gcdThresholdCount (kept ++ changed) E n t threshold -
        gcdThresholdCount (kept ++ changed) E m t threshold ≤ primeWindowBudget changed t := by
  have h := gcdThresholdCount_resample_le kept changed E n m t threshold hcongr hprime
  omega

/-- No changed coordinates means exact invariance, at every threshold. -/
theorem gcdThresholdCount_eq_of_retained_congruences
    (kept : List Nat) (E : Nat → Nat) (n m t threshold : Nat)
    (hcongr : ∀ p ∈ kept, n % (p ^ E p) = m % (p ^ E p)) :
    gcdThresholdCount kept E n t threshold = gcdThresholdCount kept E m t threshold := by
  have h := gcdThresholdCount_resample_le kept [] E n m t threshold hcongr (by simp)
  simp only [List.append_nil, primeWindowBudget, Nat.add_zero] at h
  omega

/-- Sharp CRT witness. The endpoints agree modulo 3^2. Changing only the
2-coordinate changes the threshold count by exactly ceil(4/2)=2. -/
example : 35 % 9 = 26 % 9 ∧
    gcdThresholdCount ([3] ++ [2]) (fun _ => 2) 35 4 4 = 1 ∧
    gcdThresholdCount ([3] ++ [2]) (fun _ => 2) 26 4 4 = 3 ∧
    primeWindowBudget [2] 4 = 2 := by decide

/-- The same retained residue and an empty changed block have zero cost. -/
example : gcdThresholdCount [3] (fun _ => 2) 35 4 4 =
      gcdThresholdCount [3] (fun _ => 2) 26 4 4 ∧
    primeWindowBudget [] 4 = 0 := by decide

#print axioms retained_gcdProduct_eq
#print axioms gcdThresholdCount_resample_le
#print axioms gcdThresholdCount_resample_displacement_le
#print axioms gcdThresholdCount_eq_of_retained_congruences

end Erdos461

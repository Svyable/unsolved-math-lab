import CoordinateSensitivity

namespace Erdos461

/-- Number of multiples of p in n+1,...,n+t. -/
def intervalMultipleCount (n t p : Nat) : Nat :=
  (List.range t).countP (fun i => decide (p ∣ n + i + 1))

/-- Exact endpoint formula, written without truncated subtraction. -/
theorem intervalMultipleCount_add_div (n t p : Nat) :
    intervalMultipleCount n t p + n / p = (n + t) / p := by
  induction t with
  | zero => simp [intervalMultipleCount]
  | succ t ih =>
    have hc : intervalMultipleCount n (t + 1) p =
        intervalMultipleCount n t p + if p ∣ n + t + 1 then 1 else 0 := by
      simp [intervalMultipleCount, List.range_succ, List.countP_append]
    have hs := Nat.succ_div (a := n + t) (b := p)
    rw [hc]
    by_cases h : p ∣ n + t + 1
    · simp only [ite_eq_left h] at hs ⊢
      have he : n + (t + 1) = n + t + 1 := by omega
      rw [he]
      omega
    · simp only [ite_eq_right h] at hs ⊢
      have he : n + (t + 1) = n + t + 1 := by omega
      rw [he]
      omega

/-- The sharp uniform supply of one divisibility residue in a length-t window. -/
theorem intervalMultipleCount_le_ceil (n t p : Nat) (hp : 0 < p) :
    intervalMultipleCount n t p ≤ (t + p - 1) / p := by
  have hn := Nat.mod_lt n hp
  have hm : p - 1 < p := by omega
  have hd : (p - 1) / p = 0 := Nat.div_eq_of_lt hm
  have hr : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt hm
  have ha := Nat.add_div (a := n) (b := t) hp
  have hb := Nat.add_div (a := p - 1) (b := t) hp
  have hc := intervalMultipleCount_add_div n t p
  have he : t + p - 1 = (p - 1) + t := by omega
  rw [he]
  by_cases h : p ≤ n % p + t % p
  · have h' : p ≤ p - 1 + t % p := by omega
    simp only [ite_eq_left h] at ha
    simp only [hd, hr, Nat.zero_add, ite_eq_left h'] at hb
    omega
  · by_cases h' : p ≤ p - 1 + t % p
    · simp only [ite_eq_right h] at ha
      simp only [hd, hr, Nat.zero_add, ite_eq_left h'] at hb
      omega
    · simp only [ite_eq_right h] at ha
      simp only [hd, hr, Nat.zero_add, ite_eq_right h'] at hb
      omega

/-- Elementary prime definition, kept independent of mathlib. -/
def PrimeBlock (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem gcd_eq_one_of_primeBlock_not_dvd (p m : Nat)
    (hp : PrimeBlock p) (hnot : ¬ p ∣ m) : Nat.gcd m p = 1 := by
  rcases hp.2 (Nat.gcd m p) (Nat.gcd_dvd_right m p) with h | h
  · exact h
  · have hd := Nat.gcd_dvd_left m p
    rw [h] at hd
    exact False.elim (hnot hd)

/-- Finite prime-power factor; exponent zero is allowed. -/
def gcdFactor (E : Nat → Nat) (n p i : Nat) : Nat :=
  Nat.gcd (n + i + 1) (p ^ E p)

theorem gcdFactor_one_le (E : Nat → Nat) (n p i : Nat) :
    1 ≤ gcdFactor E n p i := by
  exact Nat.gcd_pos_of_pos_left _ (by omega)

theorem gcdFactor_eq_one_off_multiple (E : Nat → Nat) (n p i : Nat)
    (hp : PrimeBlock p) (hnot : ¬ p ∣ n + i + 1) :
    gcdFactor E n p i = 1 := by
  exact Nat.gcd_pow_right_of_gcd_eq_one
    (gcd_eq_one_of_primeBlock_not_dvd p (n + i + 1) hp hnot)

/-- A transparent integer budget; repeated coordinates are charged repeatedly. -/
def primeWindowBudget (ps : List Nat) (t : Nat) : Nat :=
  match ps with
  | [] => 0
  | p :: rest => (t + p - 1) / p + primeWindowBudget rest t

theorem coordinateBudget_multiples_le (ps : List Nat) (n t : Nat)
    (hpos : ∀ p ∈ ps, 0 < p) :
    coordinateBudget ps (List.range t)
        (fun p i => decide (p ∣ n + i + 1)) ≤ primeWindowBudget ps t := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    have hp := intervalMultipleCount_le_ceil n t p (hpos p (by simp))
    have ht := ih (fun q hq => hpos q (by simp [hq]))
    change intervalMultipleCount n t p +
      coordinateBudget ps (List.range t) (fun q i => decide (q ∣ n + i + 1)) ≤
      (t + p - 1) / p + primeWindowBudget ps t
    omega

/-- Concrete arithmetic specialization of the promotion mechanism.
A changed prime costs ceil(t/p), with no factor of two. -/
theorem gcd_threshold_promotion_budget
    (ps : List Nat) (E baseline : Nat → Nat) (n m t threshold : Nat)
    (hprime : ∀ p ∈ ps, PrimeBlock p) :
    valueThresholdCount (List.range t)
        (fun i => baseline i * coordinateProduct ps (gcdFactor E m) i) threshold ≤
      valueThresholdCount (List.range t)
        (fun i => baseline i * coordinateProduct ps (gcdFactor E n) i) threshold +
        primeWindowBudget ps t ∧
    valueThresholdCount (List.range t)
        (fun i => baseline i * coordinateProduct ps (gcdFactor E n) i) threshold ≤
      valueThresholdCount (List.range t)
        (fun i => baseline i * coordinateProduct ps (gcdFactor E m) i) threshold +
        primeWindowBudget ps t := by
  have h := multiplicative_promotion_sensitivity ps (List.range t) baseline
    (gcdFactor E n) (gcdFactor E m)
    (fun p i => decide (p ∣ n + i + 1)) (fun p i => decide (p ∣ m + i + 1))
    threshold
    (by intro p _ i _; exact gcdFactor_one_le E n p i)
    (by intro p _ i _; exact gcdFactor_one_le E m p i)
    (by
      intro p hp i _ hoff
      exact gcdFactor_eq_one_off_multiple E n p i (hprime p hp)
        (by simpa using hoff))
    (by
      intro p hp i _ hoff
      exact gcdFactor_eq_one_off_multiple E m p i (hprime p hp)
        (by simpa using hoff))
  have hpos : ∀ p ∈ ps, 0 < p := by
    intro p hp
    have := (hprime p hp).1
    omega
  have hn := coordinateBudget_multiples_le ps n t hpos
  have hm := coordinateBudget_multiples_le ps m t hpos
  omega

/-- Congruence preserves the finite gcd cap. -/
theorem gcd_eq_of_mod_eq (n m q : Nat) (h : n % q = m % q) :
    Nat.gcd n q = Nat.gcd m q := by
  rw [Nat.gcd_comm n q, Nat.gcd_rec q n, h, ← Nat.gcd_rec q m, Nat.gcd_comm q m]

/-- A prime coordinate kept fixed modulo its full cap has identical factors. -/
theorem gcdFactor_eq_of_mod_eq (E : Nat → Nat) (n m p i : Nat)
    (h : n % (p ^ E p) = m % (p ^ E p)) :
    gcdFactor E n p i = gcdFactor E m p i := by
  apply gcd_eq_of_mod_eq
  rw [Nat.add_mod (n + i) 1, Nat.add_mod (m + i) 1,
    Nat.add_mod n i, Nat.add_mod m i, h]

example : intervalMultipleCount 1 4 2 = 2 ∧ (4 + 2 - 1) / 2 = 2 := by decide
example : intervalMultipleCount 2 1 3 = 1 ∧ 1 / 3 = 0 := by decide
example : intervalMultipleCount 0 0 7 = 0 ∧ primeWindowBudget [] 7 = 0 := by decide

#print axioms intervalMultipleCount_add_div
#print axioms intervalMultipleCount_le_ceil
#print axioms gcd_threshold_promotion_budget
#print axioms gcdFactor_eq_of_mod_eq

end Erdos461

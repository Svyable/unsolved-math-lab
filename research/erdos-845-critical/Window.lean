import Lean

set_option autoImplicit false

namespace Erdos845Critical

/-- The first exponent reached by multiplying by p, with an explicit finite fuel. -/
def coverAux (p t : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => if t ≤ x then 0 else coverAux p t fuel (x * p) + 1

/-- Covering is total under a linear fuel bound. -/
theorem coverAux_covers (p t fuel x : Nat) (hp : 1 < p) (hx : 0 < x)
    (hf : t ≤ x + fuel) : t ≤ x * p ^ coverAux p t fuel x := by
  induction fuel generalizing x with
  | zero => simpa [coverAux] using hf
  | succ fuel ih =>
    by_cases h : t ≤ x
    · simp [coverAux, h]
    · have hxp : x + 1 ≤ x * p := by
        have hmul := Nat.mul_le_mul_left x (show 2 ≤ p by omega)
        omega
      have hf' : t ≤ x * p + fuel := by omega
      have hx' : 0 < x * p := by omega
      have hh := ih (x * p) hx' hf'
      simpa [coverAux, h, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm,
        Nat.mul_comm] using hh

/-- Every earlier exponent is below the lower endpoint. -/
theorem coverAux_minimal (p t fuel x b : Nat) (hp : 1 < p) (hx : 0 < x)
    (hb : b < coverAux p t fuel x) : x * p ^ b < t := by
  induction fuel generalizing x b with
  | zero => simp [coverAux] at hb
  | succ fuel ih =>
    by_cases h : t ≤ x
    · simp [coverAux, h] at hb
    · simp only [coverAux, if_neg h] at hb
      cases b with
      | zero => simpa using Nat.lt_of_not_ge h
      | succ b =>
        have hb' : b < coverAux p t fuel (x * p) := by omega
        have hx' : 0 < x * p := Nat.mul_pos hx (by omega)
        have hh := ih (x * p) b hx' hb'
        simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh

/-- Unconditionally terminating exponent for a dyadic column. -/
def coverExponent (p t a : Nat) : Nat := coverAux p t t (2 ^ a)

/-- The actual smooth integer selected by the column a. -/
def windowWeight (p t a : Nat) : Nat := 2 ^ a * p ^ coverExponent p t a

theorem coverExponent_covers (p t a : Nat) (hp : 1 < p) :
    t ≤ windowWeight p t a := by
  exact coverAux_covers p t t (2^a) hp (Nat.pow_pos (by decide)) (Nat.le_add_left _ _)

theorem coverExponent_minimal (p t a b : Nat) (hp : 1 < p)
    (hb : b < coverExponent p t a) : 2^a * p^b < t :=
  coverAux_minimal p t t (2^a) b hp (Nat.pow_pos (by decide)) hb

/-- Every active dyadic column lands in the strict multiplicative window. -/
theorem windowWeight_mem (p t a : Nat) (hp : 1 < p) (ha : 2^a < p*t) :
    t ≤ windowWeight p t a ∧ windowWeight p t a < p*t := by
  refine ⟨coverExponent_covers p t a hp, ?_⟩
  unfold windowWeight
  cases he : coverExponent p t a with
  | zero => simpa [he] using ha
  | succ b =>
    have hprev := coverExponent_minimal p t a b hp (by omega)
    have hh := Nat.mul_lt_mul_of_pos_left hprev (show 0 < p by omega)
    simpa [he, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh

/-- A smooth element in a column's half-open window has the constructed exponent. -/
theorem coverExponent_unique (p t a b : Nat) (hp : 1 < p)
    (hl : t ≤ 2^a*p^b) (hu : 2^a*p^b < p*t) :
    b = coverExponent p t a := by
  have hc := coverExponent_covers p t a hp
  unfold windowWeight at hc
  by_cases hlt : b < coverExponent p t a
  · have hm := coverExponent_minimal p t a b hp hlt
    omega
  · by_cases hgt : coverExponent p t a < b
    · have hpow := Nat.pow_le_pow_of_le hp (show coverExponent p t a + 1 ≤ b by omega)
      have hh := Nat.mul_le_mul_left (2^a) hpow
      have ht := Nat.mul_le_mul_left p hc
      have hid : p * (2^a * p^coverExponent p t a) =
          2^a * p^(coverExponent p t a + 1) := by
        simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
      rw [hid] at ht
      omega
    · omega

/-- Exact column parametrization of the arithmetic window. -/
theorem smooth_window_iff (p t a b : Nat) (hp : 1 < p) :
    (t ≤ 2^a*p^b ∧ 2^a*p^b < p*t) ↔
      (2^a < p*t ∧ b = coverExponent p t a) := by
  constructor
  · intro h
    have hpow : 1 ≤ p^b := Nat.one_le_pow b p (by omega)
    have hx : 2^a ≤ 2^a * p^b := by
      simpa using Nat.mul_le_mul_left (2^a) hpow
    exact ⟨Nat.lt_of_le_of_lt hx h.2, coverExponent_unique p t a b hp h.1 h.2⟩
  · rintro ⟨ha, rfl⟩
    exact windowWeight_mem p t a hp ha

/-- The coefficient multiplying the exact dyadic power stays odd. -/
theorem window_coefficient_odd (p t a : Nat) (hp : p % 2 = 1) :
    (p^coverExponent p t a) % 2 = 1 := by
  rw [Nat.pow_mod, hp]
  simp

/-- Doubling the window shifts every existing dyadic column by one. -/
theorem coverExponent_double (p t a : Nat) (hp : 1 < p) (ha : 2^a < p*t) :
    coverExponent p (2*t) (a+1) = coverExponent p t a := by
  apply Eq.symm
  apply coverExponent_unique p (2*t) (a+1) (coverExponent p t a) hp
  · have hh := Nat.mul_le_mul_left 2 (windowWeight_mem p t a hp ha).1
    simpa [windowWeight, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh
  · have hh := Nat.mul_lt_mul_of_pos_left (windowWeight_mem p t a hp ha).2 (by decide : 0 < 2)
    simpa [windowWeight, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh

theorem windowWeight_double (p t a : Nat) (hp : 1 < p) (ha : 2^a < p*t) :
    windowWeight p (2*t) (a+1) = 2 * windowWeight p t a := by
  unfold windowWeight
  rw [coverExponent_double p t a hp ha, Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc]

/-- Distinct dyadic valuations cannot yield the same positive odd-coefficient integer. -/
theorem odd_dyadic_exponents_unique (a b u v : Nat)
    (hu : u % 2 = 1) (hv : v % 2 = 1) (he : 2^a*u = 2^b*v) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      have hm := congrArg (fun n : Nat => n % 2) he
      simp [Nat.pow_succ, Nat.mul_mod, hu] at hm
  | succ a ih =>
    cases b with
    | zero =>
      have hm := congrArg (fun n : Nat => n % 2) he
      simp [Nat.pow_succ, Nat.mul_mod, hv] at hm
    | succ b =>
      have he' : 2 * (2^a*u) = 2 * (2^b*v) := by
        simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using he
      have hcancel := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he'
      exact congrArg Nat.succ (ih b hcancel)

theorem windowWeight_injective (p t : Nat) (hp : p % 2 = 1) :
    Function.Injective (windowWeight p t) := by
  intro a b he
  exact odd_dyadic_exponents_unique a b (p^coverExponent p t a)
    (p^coverExponent p t b) (window_coefficient_odd p t a hp)
    (window_coefficient_odd p t b hp) he

/-- Raising the lower endpoint cannot lower a column's exponent. -/
theorem coverExponent_mono (p t u a : Nat) (hp : 1 < p) (htu : t ≤ u) :
    coverExponent p t a ≤ coverExponent p u a := by
  by_cases hh : coverExponent p u a < coverExponent p t a
  · have hsmall := coverExponent_minimal p t a (coverExponent p u a) hp hh
    have hlarge := coverExponent_covers p u a hp
    unfold windowWeight at hlarge
    omega
  · omega

theorem windowWeight_mono (p t u a : Nat) (hp : 1 < p) (htu : t ≤ u) :
    windowWeight p t a ≤ windowWeight p u a :=
  Nat.mul_le_mul_left (2^a) (Nat.pow_le_pow_of_le hp (coverExponent_mono p t u a hp htu))

/-- An integer-valued logarithm is specified only through its defining power bounds. -/
theorem active_column_iff (p t k a : Nat)
    (hl : 2^(k-1) < p*t) (hu : p*t ≤ 2^k) :
    2^a < p*t ↔ a < k := by
  constructor
  · intro ha
    by_cases hk : k ≤ a
    · have hpow := Nat.pow_le_pow_of_le (by decide : 1 < 2) hk
      omega
    · omega
  · intro ha
    have hpow := Nat.pow_le_pow_of_le (by decide : 1 < 2) (show a ≤ k-1 by omega)
    omega

/-- Sum of the first k constructed arithmetic columns. -/
def windowSum (p t : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => windowWeight p t k + windowSum p t k

theorem windowSum_lower (p t k : Nat) (hp : 1 < p) :
    k*t ≤ windowSum p t k := by
  induction k with
  | zero => simp [windowSum]
  | succ k ih =>
    have hnew := coverExponent_covers p t k hp
    simp only [windowSum, Nat.add_mul, Nat.one_mul]
    omega

theorem windowSum_upper (p t k : Nat) (hp : 1 < p)
    (ha : ∀ a, a < k → 2^a < p*t) :
    windowSum p t k ≤ k*(p*t) := by
  induction k with
  | zero => simp [windowSum]
  | succ k ih =>
    have hnew := (windowWeight_mem p t k hp (ha k (by omega))).2
    have hrec := ih (fun a h => ha a (by omega))
    simp only [windowSum, Nat.add_mul, Nat.one_mul]
    omega

/-- Exact doubling law: twice the old sum, plus the newly entering odd column. -/
theorem windowSum_double (p t k : Nat) (hp : 1 < p)
    (ha : ∀ a, a < k → 2^a < p*t) :
    windowSum p (2*t) (k+1) = 2*windowSum p t k + windowWeight p (2*t) 0 := by
  induction k with
  | zero => simp [windowSum]
  | succ k ih =>
    have hrec := ih (fun a h => ha a (by omega))
    have hnew := windowWeight_double p t k hp (ha k (by omega))
    simp only [windowSum] at hrec hnew ⊢
    rw [hnew, hrec]
    omega

/-- The doubled centers advance by at least the full lower-endpoint mass. -/
theorem windowSum_double_gap (p t k : Nat) (hp : 1 < p)
    (ha : ∀ a, a < k → 2^a < p*t) :
    windowSum p t k + k*t ≤ windowSum p (2*t) (k+1) := by
  rw [windowSum_double p t k hp ha]
  have hh := windowSum_lower p t k hp
  omega

theorem coverAux_zero (p t fuel x : Nat) (h : t ≤ x) :
    coverAux p t fuel x = 0 := by
  cases fuel <;> simp [coverAux, h]

theorem coverExponent_zero (p t a : Nat) (h : t ≤ 2^a) :
    coverExponent p t a = 0 := coverAux_zero p t t (2^a) h

theorem windowWeight_of_le (p t a : Nat) (h : t ≤ 2^a) :
    windowWeight p t a = 2^a := by
  simp [windowWeight, coverExponent_zero p t a h]

/-- At a unit step, each existing column either stays put or replaces t by pt. -/
theorem windowWeight_step (p t a : Nat) (hp : 1 < p) (ht : 0 < t)
    (ha : 2^a < p*t) :
    windowWeight p (t+1) a =
      if windowWeight p t a = t then p*t else windowWeight p t a := by
  have hmem := windowWeight_mem p t a hp ha
  have hpt : t + 1 ≤ p*t := by
    have hh := Nat.mul_le_mul_right t (show 2 ≤ p by omega)
    omega
  have hnext : p*t < p*(t+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  by_cases he : windowWeight p t a = t
  · rw [if_pos he]
    have hid : 2^a*p^(coverExponent p t a+1) = p*t := by
      rw [Nat.pow_succ]
      have he' : 2^a*p^coverExponent p t a = t := he
      calc
        2^a*(p^coverExponent p t a*p) = (2^a*p^coverExponent p t a)*p := by
          rw [Nat.mul_assoc]
        _ = t*p := by rw [he']
        _ = p*t := Nat.mul_comm _ _
    have heq := coverExponent_unique p (t+1) a (coverExponent p t a+1) hp
      (by rw [hid]; exact hpt) (by rw [hid]; exact hnext)
    unfold windowWeight
    rw [← heq, hid]
  · rw [if_neg he]
    have hl : t+1 ≤ 2^a*p^coverExponent p t a := by
      change t+1 ≤ windowWeight p t a
      omega
    have hu : 2^a*p^coverExponent p t a < p*(t+1) :=
      Nat.lt_trans hmem.2 hnext
    have heq := coverExponent_unique p (t+1) a (coverExponent p t a) hp hl hu
    unfold windowWeight
    rw [heq]

/-- If the lower endpoint is absent, existing columns have exactly the same sum. -/
theorem windowSum_step_of_no_exit (p t k : Nat) (hp : 1 < p) (ht : 0 < t)
    (ha : ∀ a, a < k → 2^a < p*t)
    (hn : ∀ a, a < k → windowWeight p t a ≠ t) :
    windowSum p (t+1) k = windowSum p t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hrec := ih (fun a h => ha a (by omega)) (fun a h => hn a (by omega))
    have hnew := windowWeight_step p t k hp ht (ha k (by omega))
    rw [if_neg (hn k (by omega))] at hnew
    simp only [windowSum]
    rw [hrec, hnew]

/-- Only one old column can expire at each integer endpoint. -/
theorem windowSum_step_bound (p t k : Nat) (hp : 1 < p) (ho : p % 2 = 1)
    (ht : 0 < t) (ha : ∀ a, a < k → 2^a < p*t) :
    windowSum p (t+1) k ≤ windowSum p t k + (p-1)*t := by
  induction k with
  | zero => simp [windowSum]
  | succ k ih =>
    have htail : ∀ a, a < k → 2^a < p*t := fun a h => ha a (by omega)
    have hnew := windowWeight_step p t k hp ht (ha k (by omega))
    by_cases he : windowWeight p t k = t
    · have hn : ∀ a, a < k → windowWeight p t a ≠ t := by
        intro a hak hea
        have hid := windowWeight_injective p t ho (hea.trans he.symm)
        omega
      have hrec := windowSum_step_of_no_exit p t k hp ht htail hn
      rw [if_pos he] at hnew
      simp only [windowSum]
      rw [hrec, hnew, he]
      have hid : p*t = t+(p-1)*t := by
        calc
          p*t = (1+(p-1))*t := by rw [Nat.add_sub_of_le (show 1 ≤ p by omega)]
          _ = t+(p-1)*t := by rw [Nat.add_mul, Nat.one_mul]
      omega
    · have hrec := ih htail
      rw [if_neg he] at hnew
      simp only [windowSum]
      rw [hnew]
      omega

/-- Number of active dyadic columns, defined constructively without real logarithms. -/
def columnCount (p t : Nat) : Nat := coverExponent 2 (p*t) 0

theorem columnCount_covers (p t : Nat) :
    p*t ≤ 2^columnCount p t := by
  simpa [windowWeight, columnCount] using coverExponent_covers 2 (p*t) 0 (by decide)

theorem columnCount_minimal (p t a : Nat) (ha : a < columnCount p t) :
    2^a < p*t := by
  simpa using coverExponent_minimal 2 (p*t) 0 a (by decide) ha

theorem active_column_iff_count (p t a : Nat) :
    2^a < p*t ↔ a < columnCount p t := by
  constructor
  · intro ha
    by_cases hk : columnCount p t ≤ a
    · have hpow := Nat.pow_le_pow_of_le (by decide : 1 < 2) hk
      have hcover := columnCount_covers p t
      omega
    · omega
  · exact columnCount_minimal p t a

theorem columnCount_mono (p t u : Nat) (htu : t ≤ u) :
    columnCount p t ≤ columnCount p u :=
  coverExponent_mono 2 (p*t) (p*u) 0 (by decide) (Nat.mul_le_mul_left p htu)

theorem columnCount_double (p t : Nat) (hp : 0 < p) (ht : 0 < t) :
    columnCount p (2*t) = columnCount p t + 1 := by
  have hpt : 0 < p*t := Nat.mul_pos hp ht
  have hl := columnCount_covers p t
  have hu : 2^columnCount p t < 2*(p*t) := by
    simpa [windowWeight, columnCount] using
      (windowWeight_mem 2 (p*t) 0 (by decide) (by simp; omega)).2
  have hlo : 2*(p*t) ≤ 2^0*2^(columnCount p t+1) := by
    simpa [Nat.pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left 2 hl
  have hup : 2^0*2^(columnCount p t+1) < 2*(2*(p*t)) := by
    simpa [Nat.pow_succ, Nat.mul_comm] using
      Nat.mul_lt_mul_of_pos_left hu (by decide : 0 < 2)
  have he := coverExponent_unique 2 (2*(p*t)) 0 (columnCount p t+1)
    (by decide) hlo hup
  change coverExponent 2 (p*(2*t)) 0 = columnCount p t+1
  have harg : p*(2*t) = 2*(p*t) := Nat.mul_left_comm p 2 t
  rw [harg]
  exact he.symm

theorem columnCount_step (p t : Nat) (hp : 0 < p) (ht : 0 < t) :
    columnCount p t ≤ columnCount p (t+1) ∧
      columnCount p (t+1) ≤ columnCount p t + 1 := by
  refine ⟨columnCount_mono p t (t+1) (by omega), ?_⟩
  have hh := columnCount_mono p (t+1) (2*t) (by omega)
  rw [columnCount_double p t hp ht] at hh
  exact hh

def actualWindowSum (p t : Nat) : Nat := windowSum p t (columnCount p t)

theorem windowSum_endpoint_mono (p t u k : Nat) (hp : 1 < p) (htu : t ≤ u) :
    windowSum p t k ≤ windowSum p u k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hn := windowWeight_mono p t u k hp htu
    simp only [windowSum]
    omega

theorem windowSum_count_mono (p t k l : Nat) (hkl : k ≤ l) :
    windowSum p t k ≤ windowSum p t l := by
  induction l with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    exact Nat.le_refl _
  | succ l ih =>
    by_cases hk : k ≤ l
    · have hh := ih hk
      simp only [windowSum]
      omega
    · have he : k = l+1 := by omega
      subst k
      exact Nat.le_refl _

theorem actualWindowSum_mono (p t u : Nat) (hp : 1 < p) (htu : t ≤ u) :
    actualWindowSum p t ≤ actualWindowSum p u := by
  exact Nat.le_trans (windowSum_endpoint_mono p t u (columnCount p t) hp htu)
    (windowSum_count_mono p u (columnCount p t) (columnCount p u)
      (columnCount_mono p t u htu))

theorem actualWindowSum_double_gap (p t : Nat) (hp : 1 < p) (ht : 0 < t) :
    actualWindowSum p t + columnCount p t*t ≤ actualWindowSum p (2*t) := by
  unfold actualWindowSum
  rw [columnCount_double p t (by omega) ht]
  exact windowSum_double_gap p t (columnCount p t) hp (columnCount_minimal p t)

theorem actualWindowSum_step_bound (p t : Nat) (hp : 1 < p)
    (ho : p % 2 = 1) (ht : 0 < t) :
    actualWindowSum p (t+1) ≤ actualWindowSum p t + (p-1)*t + p*(t+1) := by
  have hs := windowSum_step_bound p t (columnCount p t) hp ho ht
    (columnCount_minimal p t)
  have hc := columnCount_step p t (by omega) ht
  have hcases : columnCount p (t+1) = columnCount p t ∨
      columnCount p (t+1) = columnCount p t+1 := by omega
  rcases hcases with he | he
  · unfold actualWindowSum
    rw [he]
    omega
  · have ha : 2^(columnCount p t) < p*(t+1) :=
      columnCount_minimal p (t+1) (columnCount p t) (by omega)
    have hn := (windowWeight_mem p (t+1) (columnCount p t) hp ha).2
    unfold actualWindowSum
    rw [he]
    simp only [windowSum]
    omega

theorem actualWindowSum_step_dyadic (p t T : Nat) (hp : 1 < p)
    (ho : p % 2 = 1) (ht : 0 < t) (hT : t < 2*T) :
    actualWindowSum p (t+1) ≤ actualWindowSum p t + 4*p*T := by
  have hs := actualWindowSum_step_bound p t hp ho ht
  have h1 : (p-1)*t ≤ 2*p*T := by
    calc
      (p-1)*t ≤ p*t := Nat.mul_le_mul_right t (Nat.sub_le p 1)
      _ ≤ p*(2*T) := Nat.mul_le_mul_left p (by omega)
      _ = 2*p*T := by rw [← Nat.mul_assoc, Nat.mul_comm p 2]
  have h2 : p*(t+1) ≤ 2*p*T := by
    have hh := Nat.mul_le_mul_left p (show t+1 ≤ 2*T by omega)
    rw [Nat.mul_left_comm p 2 T] at hh
    simpa only [Nat.mul_assoc] using hh
  simp only [Nat.mul_assoc] at h1 h2 ⊢
  omega

theorem window_example :
    windowWeight 3 5 0 = 9 ∧ windowWeight 3 5 1 = 6 ∧
      windowWeight 3 5 2 = 12 ∧ windowWeight 3 5 3 = 8 ∧
      windowSum 3 5 4 = 35 := by decide

/-- Dropping oddness permits two different dyadic columns to coincide. -/
theorem even_multiplier_collision :
    windowWeight 2 2 0 = windowWeight 2 2 1 := by decide

#print axioms coverExponent_covers
#print axioms smooth_window_iff
#print axioms windowWeight_injective
#print axioms windowWeight_mono
#print axioms active_column_iff
#print axioms windowSum_upper
#print axioms windowSum_double_gap
#print axioms windowWeight_step
#print axioms windowSum_step_bound
#print axioms window_example
#print axioms even_multiplier_collision
#print axioms actualWindowSum_double_gap
#print axioms actualWindowSum_step_dyadic

end Erdos845Critical

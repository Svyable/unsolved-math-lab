import Init

set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-!
# The two-color K_{3,b} matching identity

This file uses only Lean's core libraries. Columns are natural numbers below b.
A two-edge matching is encoded by the increasing pair of its row indices
(0,1), (0,2), or (1,2), and the corresponding distinct columns. A three-edge
matching is encoded by its three distinct columns in row order. Each unordered
edge matching is therefore represented once. Values of color outside [0,b)
are ignored.

The certified target is a matching-count identity and the exact optimum of its
scaled matching polynomial. Endpoint refinement, cylinder inclusion-exclusion
and the CRT-density transport are separate theorems, not assumptions hidden
inside these definitions.
-/

namespace Erdos278

/-- Sum over natural numbers strictly below n. -/
def countSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => countSum n f + f n

@[simp] theorem countSum_zero (f : Nat → Nat) : countSum 0 f = 0 := rfl
@[simp] theorem countSum_succ (n : Nat) (f : Nat → Nat) :
    countSum (n + 1) f = countSum n f + f n := rfl

theorem countSum_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : countSum n f = countSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [countSum_succ, countSum_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem countSum_add (n : Nat) (f g : Nat → Nat) :
    countSum n (fun i => f i + g i) = countSum n f + countSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countSum_succ, ih]; omega

theorem countSum_mul (n a : Nat) (f : Nat → Nat) :
    countSum n (fun i => a * f i) = a * countSum n f := by
  induction n with
  | zero => simp [countSum]
  | succ n ih => simp only [countSum_succ, ih, Nat.mul_add]

@[simp] theorem countSum_const (n a : Nat) : countSum n (fun _ => a) = n * a := by
  induction n with
  | zero => simp [countSum]
  | succ n ih => simp only [countSum_succ, ih, Nat.succ_mul]

theorem countSum_comm (n m : Nat) (f : Nat → Nat → Nat) :
    countSum n (fun i => countSum m (f i)) =
    countSum m (fun j => countSum n (fun i => f i j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [countSum_succ, countSum_add, ih]

theorem countSum_single {n i : Nat} (hi : i < n) (a : Nat) :
    countSum n (fun k => if k = i then a else 0) = a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst i
      rw [countSum_succ]
      have hz : countSum n (fun k => if k = n then a else 0) = 0 := by
        calc
          _ = countSum n (fun _ => 0) :=
            countSum_congr (fun k hk => by simp [show k ≠ n by omega])
          _ = 0 := by simp
      simp [hz]
    · rw [countSum_succ, ih (by omega)]
      simp [show n ≠ i from Ne.symm h]

theorem countSum_avoid_one {n i : Nat} (hi : i < n) (a : Nat) :
    countSum n (fun k => if k ≠ i then a else 0) = (n - 1) * a := by
  have hsplit : countSum n (fun k =>
      (if k ≠ i then a else 0) + (if k = i then a else 0)) = n * a := by
    calc
      _ = countSum n (fun _ => a) := countSum_congr (fun k _ => by
        by_cases hki : k = i <;> simp [hki])
      _ = _ := countSum_const n a
  rw [countSum_add, countSum_single hi] at hsplit
  have hmul : n * a = (n - 1) * a + a := by
    calc
      n * a = ((n - 1) + 1) * a := congrArg (fun t => t * a) (by omega)
      _ = _ := by rw [Nat.add_mul]; simp
  omega

theorem countSum_avoid_two {n i j : Nat} (hi : i < n) (hj : j < n)
    (hne : i ≠ j) (a : Nat) :
    countSum n (fun k => if k ≠ i ∧ k ≠ j then a else 0) = (n - 2) * a := by
  have hsplit : countSum n (fun k =>
      (if k ≠ i ∧ k ≠ j then a else 0) +
      (if k = i then a else 0) + (if k = j then a else 0)) = n * a := by
    calc
      _ = countSum n (fun _ => a) := countSum_congr (fun k _ => by
        by_cases hki : k = i
        · subst k; simp [hne]
        · by_cases hkj : k = j
          · subst k; simp [hki]
          · simp [hki, hkj])
      _ = _ := countSum_const n a
  rw [countSum_add, countSum_add, countSum_single hi, countSum_single hj] at hsplit
  have hn : 2 ≤ n := by omega
  have hmul : n * a = (n - 2) * a + 2 * a := by
    calc
      n * a = ((n - 2) + 2) * a := congrArg (fun t => t * a) (by omega)
      _ = _ := Nat.add_mul _ _ _
  omega

/-- Sum over canonical column choices for a two-edge matching on fixed rows. -/
def pairSum (b : Nat) (f : Nat → Nat → Nat) : Nat :=
  countSum b (fun i => countSum b (fun j => if i ≠ j then f i j else 0))

/-- Sum over three-edge matchings, with columns in row order. -/
def tripleSum (b : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  countSum b (fun i => countSum b (fun j => countSum b (fun k =>
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0)))

theorem pairSum_const (b a : Nat) : pairSum b (fun _ _ => a) = b * (b - 1) * a := by
  unfold pairSum
  calc
    _ = countSum b (fun _ => (b - 1) * a) := countSum_congr (fun i hi => by
      calc
        _ = countSum b (fun j => if j ≠ i then a else 0) :=
          countSum_congr (fun j _ => by simp [ne_comm])
        _ = _ := countSum_avoid_one hi a)
    _ = _ := by rw [countSum_const]; exact (Nat.mul_assoc _ _ _).symm

theorem tripleSum_first_pair (b : Nat) (f : Nat → Nat → Nat) :
    tripleSum b (fun i j _ => f i j) = (b - 2) * pairSum b f := by
  unfold tripleSum pairSum
  rw [← countSum_mul]
  apply countSum_congr
  intro i hi
  rw [← countSum_mul]
  apply countSum_congr
  intro j hj
  by_cases hij : i ≠ j
  · calc
      _ = countSum b (fun k => if k ≠ i ∧ k ≠ j then f i j else 0) :=
        countSum_congr (fun k _ => by
          have hg : (i ≠ j ∧ i ≠ k ∧ j ≠ k) ↔ (k ≠ i ∧ k ≠ j) := by omega
          simp only [hg])
      _ = (b - 2) * f i j := countSum_avoid_two hi hj hij (f i j)
      _ = _ := by simp [hij]
  · simp [hij]

theorem tripleSum_swap12 (b : Nat) (f : Nat → Nat → Nat → Nat) :
    tripleSum b (fun i j k => f j i k) = tripleSum b f := by
  unfold tripleSum
  rw [countSum_comm]
  apply countSum_congr
  intro i _
  apply countSum_congr
  intro j _
  apply countSum_congr
  intro k _
  congr 1
  simp [ne_comm, and_comm]

theorem tripleSum_swap23 (b : Nat) (f : Nat → Nat → Nat → Nat) :
    tripleSum b (fun i j k => f i k j) = tripleSum b f := by
  unfold tripleSum
  apply countSum_congr
  intro i _
  rw [countSum_comm]
  apply countSum_congr
  intro j _
  apply countSum_congr
  intro k _
  congr 1
  simp [ne_comm, and_left_comm]

theorem tripleSum_outer_pair (b : Nat) (f : Nat → Nat → Nat) :
    tripleSum b (fun i _ k => f i k) = (b - 2) * pairSum b f := by
  calc
    _ = tripleSum b (fun i j _ => f i j) := tripleSum_swap23 b (fun i j _ => f i j)
    _ = _ := tripleSum_first_pair b f

theorem tripleSum_last_pair (b : Nat) (f : Nat → Nat → Nat) :
    tripleSum b (fun _ j k => f j k) = (b - 2) * pairSum b f := by
  calc
    _ = tripleSum b (fun i _ k => f i k) := tripleSum_swap12 b (fun i _ k => f i k)
    _ = _ := tripleSum_outer_pair b f

theorem tripleSum_add (b : Nat) (f g : Nat → Nat → Nat → Nat) :
    tripleSum b (fun i j k => f i j k + g i j k) = tripleSum b f + tripleSum b g := by
  unfold tripleSum
  rw [← countSum_add]
  apply countSum_congr
  intro i _
  rw [← countSum_add]
  apply countSum_congr
  intro j _
  rw [← countSum_add]
  apply countSum_congr
  intro k _
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k <;> simp [h]

theorem tripleSum_mul (b a : Nat) (f : Nat → Nat → Nat → Nat) :
    tripleSum b (fun i j k => a * f i j k) = a * tripleSum b f := by
  unfold tripleSum
  rw [← countSum_mul]
  apply countSum_congr
  intro i _
  rw [← countSum_mul]
  apply countSum_congr
  intro j _
  rw [← countSum_mul]
  apply countSum_congr
  intro k _
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k <;> simp [h]

theorem tripleSum_const (b a : Nat) :
    tripleSum b (fun _ _ _ => a) = b * (b - 1) * (b - 2) * a := by
  rw [tripleSum_first_pair, pairSum_const]
  ac_rfl

/-- Same-color indicator for two edges. -/
def same (a b : Bool) : Nat := if a = b then 1 else 0

/-- Same-color indicator for three edges. -/
def monochromatic (a b c : Bool) : Nat := if a = b ∧ b = c then 1 else 0

theorem binary_triple_identity (a b c : Bool) :
    same a b + same a c + same b c = 1 + 2 * monochromatic a b c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Both colors, each unordered two-edge matching counted once. -/
def monoPairs (b : Nat) (color : Fin 3 → Nat → Bool) : Nat :=
  pairSum b (fun i j => same (color 0 i) (color 1 j)) +
  pairSum b (fun i j => same (color 0 i) (color 2 j)) +
  pairSum b (fun i j => same (color 1 i) (color 2 j))

/-- Both colors, each unordered three-edge matching counted once. -/
def monoTriples (b : Nat) (color : Fin 3 → Nat → Bool) : Nat :=
  tripleSum b (fun i j k => monochromatic (color 0 i) (color 1 j) (color 2 k))

/-- Double-count monochromatic pairs extended to three-edge matchings. -/
theorem matching_identity (b : Nat) (color : Fin 3 → Nat → Bool) :
    (b - 2) * monoPairs b color =
      b * (b - 1) * (b - 2) + 2 * monoTriples b color := by
  have h01 := tripleSum_first_pair b (fun i j => same (color 0 i) (color 1 j))
  have h02 := tripleSum_outer_pair b (fun i j => same (color 0 i) (color 2 j))
  have h12 := tripleSum_last_pair b (fun i j => same (color 1 i) (color 2 j))
  calc
    (b - 2) * monoPairs b color =
        tripleSum b (fun i j _ => same (color 0 i) (color 1 j)) +
        tripleSum b (fun i _ k => same (color 0 i) (color 2 k)) +
        tripleSum b (fun _ j k => same (color 1 j) (color 2 k)) := by
      unfold monoPairs
      rw [Nat.mul_add, Nat.mul_add, ← h01, ← h02, ← h12]
    _ = tripleSum b (fun i j k =>
        same (color 0 i) (color 1 j) + same (color 0 i) (color 2 k) +
        same (color 1 j) (color 2 k)) := by
      rw [tripleSum_add, tripleSum_add]
    _ = tripleSum b (fun i j k =>
        1 + 2 * monochromatic (color 0 i) (color 1 j) (color 2 k)) := by
      congr 1
      funext i j k
      exact binary_triple_identity _ _ _
    _ = b * (b - 1) * (b - 2) + 2 * monoTriples b color := by
      rw [tripleSum_add, tripleSum_const, tripleSum_mul]
      simp only [Nat.mul_one, monoTriples]

/-- One entire row has the first color; the other two have the second. -/
def rowSplit (r : Fin 3) (_ : Nat) : Bool := decide (r = 0)

theorem rowSplit_no_triples (b : Nat) : monoTriples b rowSplit = 0 := by
  change tripleSum b (fun _ _ _ => 0) = 0
  rw [tripleSum_const]
  simp

theorem rowSplit_pairs (b : Nat) : monoPairs b rowSplit = b * (b - 1) := by
  change pairSum b (fun _ _ => 0) + pairSum b (fun _ _ => 0) +
    pairSum b (fun _ _ => 1) = b * (b - 1)
  simp [pairSum_const]

/-- Lower bound for the pair-minus-triple penalty at reciprocal scale 1/d. -/
theorem matching_penalty_lower (b d : Nat) (color : Fin 3 → Nat → Bool)
    (hb : 3 ≤ b) (hd : b - 2 ≤ 2 * d) :
    b * (b - 1) * d + monoTriples b color ≤ monoPairs b color * d := by
  have hr : 0 < b - 2 := by omega
  have hid := matching_identity b color
  have hm : (b - 2) * monoTriples b color ≤ (2 * d) * monoTriples b color :=
    Nat.mul_le_mul_right _ hd
  have hscaled : (b - 2) * (b * (b - 1) * d + monoTriples b color) ≤
      (b - 2) * (monoPairs b color * d) := by
    calc
      _ = (b * (b - 1) * (b - 2)) * d + (b - 2) * monoTriples b color := by
        rw [Nat.mul_add]
        congr 1
        ac_rfl
      _ ≤ (b * (b - 1) * (b - 2)) * d + (2 * d) * monoTriples b color :=
        Nat.add_le_add_left hm _
      _ = (b - 2) * (monoPairs b color * d) := by
        have heq := congrArg (fun t => t * d) hid
        rw [Nat.add_mul] at heq
        calc
          _ = (b * (b - 1) * (b - 2)) * d + (2 * monoTriples b color) * d := by
            congr 1
            ac_rfl
          _ = ((b - 2) * monoPairs b color) * d := heq.symm
          _ = _ := Nat.mul_assoc _ _ _
  exact Nat.le_of_mul_le_mul_left hscaled hr

/-- d^3 times the two-layer uniform matching polynomial, q=1/d. -/
def scaledScore (b d : Nat) (color : Fin 3 → Nat → Bool) : Int :=
  Int.ofNat (3 * b * d * d) - Int.ofNat (monoPairs b color * d) +
    Int.ofNat (monoTriples b color)

/-- Exact algebraic optimum; product-space transport is intentionally separate. -/
theorem scaledScore_le (b d : Nat) (color : Fin 3 → Nat → Bool)
    (hb : 3 ≤ b) (hd : b - 2 ≤ 2 * d) :
    scaledScore b d color ≤
      Int.ofNat (3 * b * d * d) - Int.ofNat (b * (b - 1) * d) := by
  have hp := matching_penalty_lower b d color hb hd
  have hz : Int.ofNat (b * (b - 1) * d + monoTriples b color) ≤
      Int.ofNat (monoPairs b color * d) := Int.ofNat_le.mpr hp
  change Int.ofNat (b * (b - 1) * d) + Int.ofNat (monoTriples b color) ≤
    Int.ofNat (monoPairs b color * d) at hz
  unfold scaledScore
  omega

theorem rowSplit_attains (b d : Nat) :
    scaledScore b d rowSplit =
      Int.ofNat (3 * b * d * d) - Int.ofNat (b * (b - 1) * d) := by
  simp [scaledScore, rowSplit_pairs, rowSplit_no_triples]

theorem matching_polynomial_optimum (b d : Nat) (hb : 3 ≤ b)
    (hd : b - 2 ≤ 2 * d) :
    (∀ color : Fin 3 → Nat → Bool, scaledScore b d color ≤
      Int.ofNat (3 * b * d * d) - Int.ofNat (b * (b - 1) * d)) ∧
    (∃ color : Fin 3 → Nat → Bool, scaledScore b d color =
      Int.ofNat (3 * b * d * d) - Int.ofNat (b * (b - 1) * d)) := by
  exact ⟨fun color => scaledScore_le b d color hb hd, rowSplit, rowSplit_attains b d⟩

/-- The full-capacity range from the product theorem meets the polynomial sign condition. -/
theorem full_capacity_polynomial_optimum (b dL dR : Nat) (hb : 3 ≤ b)
    (hL : b ≤ dL) (hR : 3 ≤ dR) :
    (∀ color : Fin 3 → Nat → Bool, scaledScore b (dL * dR) color ≤
      Int.ofNat (3 * b * (dL * dR) * (dL * dR)) -
        Int.ofNat (b * (b - 1) * (dL * dR))) ∧
    (∃ color : Fin 3 → Nat → Bool, scaledScore b (dL * dR) color =
      Int.ofNat (3 * b * (dL * dR) * (dL * dR)) -
        Int.ofNat (b * (b - 1) * (dL * dR))) := by
  apply matching_polynomial_optimum b (dL * dR) hb
  have hprod : dL ≤ dL * dR := by
    calc
      dL = dL * 1 := (Nat.mul_one _).symm
      _ ≤ dL * dR := Nat.mul_le_mul_left dL (by omega)
  omega

/-- For b=2, two differently colored column stars have no same-color matching. -/
def columnSplit (_ : Fin 3) (j : Nat) : Bool := decide (j = 0)

theorem two_column_boundary :
    monoPairs 2 columnSplit = 0 ∧ monoTriples 2 columnSplit = 0 := by decide

/-- A concrete falsifier of extending the b≥3 optimum to b=2 (d=6). -/
theorem two_column_invalid_extension :
    scaledScore 2 6 columnSplit >
      Int.ofNat (3 * 2 * 6 * 6) - Int.ofNat (2 * (2 - 1) * 6) := by decide

theorem three_column_positive_control :
    monoPairs 3 rowSplit = 6 ∧ monoTriples 3 rowSplit = 0 := by decide

theorem three_column_mono_control :
    monoPairs 3 (fun _ _ => true) = 18 ∧
      monoTriples 3 (fun _ _ => true) = 6 := by decide

#print axioms matching_identity
#print axioms matching_penalty_lower
#print axioms matching_polynomial_optimum
#print axioms full_capacity_polynomial_optimum
#print axioms two_column_invalid_extension

end Erdos278

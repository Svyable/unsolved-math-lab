import Lean

set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos278TwoLayer

/-- Sum over the integers `0,...,n-1`, using only Lean's core library. -/
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

@[simp] theorem sumN_zero (f : Nat → Nat) : sumN 0 f = 0 := rfl
@[simp] theorem sumN_succ (n : Nat) (f : Nat → Nat) :
    sumN (n + 1) f = sumN n f + f n := rfl

theorem sumN_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN_succ]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

@[simp] theorem sumN_const (n k : Nat) : sumN n (fun _ => k) = n * k := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.succ_mul]

theorem sumN_add (n : Nat) (f g : Nat → Nat) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumN_succ, ih]; omega

theorem sumN_mul (n : Nat) (f : Nat → Nat) (k : Nat) :
    sumN n (fun i => f i * k) = sumN n f * k := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.add_mul]

theorem sumN_mul_left (n : Nat) (f : Nat → Nat) (k : Nat) :
    sumN n (fun i => k * f i) = k * sumN n f := by
  simpa [Nat.mul_comm] using sumN_mul n f k

theorem sumN_comm (n m : Nat) (f : Nat → Nat → Nat) :
    sumN n (fun i => sumN m (f i)) =
      sumN m (fun j => sumN n (fun i => f i j)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, sumN_add]

theorem sumN_single (n i k : Nat) :
    sumN n (fun j => if j = i then k else 0) = if i < n then k else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sumN_succ, ih]
    split <;> split <;> split <;> omega

theorem sumN_erase_one (n i k : Nat) (hi : i < n) :
    sumN n (fun j => if j = i then 0 else k) = (n - 1) * k := by
  have h := sumN_add n (fun j => if j = i then k else 0)
    (fun j => if j = i then 0 else k)
  have hp : (fun j => (if j = i then k else 0) + (if j = i then 0 else k)) =
      (fun _ : Nat => k) := by funext j; split <;> simp_all
  rw [hp, sumN_const, sumN_single, ite_eq_left hi] at h
  have hn : n = (n-1)+1 := by omega
  have hn' : n*k = (n-1)*k+k := by rw [hn] at ⊢; simp [Nat.add_mul]
  omega

theorem sumN_erase_two (n i j k : Nat) (hi : i < n) (hj : j < n)
    (hij : i ≠ j) :
    sumN n (fun a => if a = i ∨ a = j then 0 else k) = (n - 2) * k := by
  have h := sumN_add n (fun a => if a = j then k else 0)
    (fun a => if a = i ∨ a = j then 0 else k)
  have hp : (fun a => (if a = j then k else 0) +
      (if a = i ∨ a = j then 0 else k)) =
      (fun a => if a = i then 0 else k) := by
    funext a
    by_cases ha : a = i <;> by_cases hb : a = j <;> simp_all
  rw [hp, sumN_erase_one n i k hi, sumN_single, ite_eq_left hj] at h
  have hn : n-1 = (n-2)+1 := by omega
  have hn' : (n-1)*k = (n-2)*k+k := by rw [hn]; simp [Nat.add_mul]
  omega

/-- Equality indicator for a two-color edge coloring. -/
def eqBit (a b : Bool) : Nat := if a = b then 1 else 0

/-- Indicator that all three edges have the same color. -/
def tripleBit (a b c : Bool) : Nat := if a = b ∧ b = c then 1 else 0

/-- Every binary triple has one monochromatic pair, and a monochromatic
    triple has two additional monochromatic pairs. -/
theorem binary_triple_identity (a b c : Bool) :
    eqBit a b + eqBit a c + eqBit b c = 1 + 2 * tripleBit a b c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Sum over ordered triples of columns. -/
def sum3 (n : Nat) (F : Nat → Nat → Nat → Nat) : Nat :=
  sumN n (fun i => sumN n (fun j => sumN n (F i j)))

theorem sum3_congr {n : Nat} {F G : Nat → Nat → Nat → Nat}
    (h : ∀ i j k, i < n → j < n → k < n → F i j k = G i j k) :
    sum3 n F = sum3 n G := by
  apply sumN_congr
  intro i hi
  apply sumN_congr
  intro j hj
  apply sumN_congr
  intro k hk
  exact h i j k hi hj hk

theorem sum3_add (n : Nat) (F G : Nat → Nat → Nat → Nat) :
    sum3 n (fun i j k => F i j k + G i j k) = sum3 n F + sum3 n G := by
  simp only [sum3, sumN_add]

theorem sum3_mul_left (n : Nat) (F : Nat → Nat → Nat → Nat) (c : Nat) :
    sum3 n (fun i j k => c * F i j k) = c * sum3 n F := by
  simp only [sum3, sumN_mul_left]

theorem sum3_swap12 (n : Nat) (F : Nat → Nat → Nat → Nat) :
    sum3 n F = sum3 n (fun i j k => F j i k) := by
  exact sumN_comm n n (fun i j => sumN n (F i j))

theorem sum3_swap23 (n : Nat) (F : Nat → Nat → Nat → Nat) :
    sum3 n F = sum3 n (fun i j k => F i k j) := by
  apply sumN_congr
  intro i _
  exact sumN_comm n n (F i)

/-- A genuine three-edge matching uses different columns in its three
    distinguished rows. Each such matching occurs exactly once. -/
def distinct3 (i j k : Nat) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

instance (i j k : Nat) : Decidable (distinct3 i j k) := inferInstanceAs
  (Decidable (i ≠ j ∧ i ≠ k ∧ j ≠ k))

/-- Count monochromatic two-edge matchings for the given two rows.
    Row order is fixed; columns must be different. -/
def pairCount (n : Nat) (f g : Nat → Bool) : Nat :=
  sumN n (fun i => sumN n (fun j => if i ≠ j then eqBit (f i) (g j) else 0))

/-- Count all unordered monochromatic two-edge matchings in K₃,n.
    The three row pairs distinguish the three summands. -/
def monoPairs (n : Nat) (f g h : Nat → Bool) : Nat :=
  pairCount n f g + pairCount n f h + pairCount n g h

/-- Count all unordered monochromatic three-edge matchings in K₃,n.
    The row order uniquely identifies their ordered column triple. -/
def monoTriples (n : Nat) (f g h : Nat → Bool) : Nat :=
  sum3 n (fun i j k => if distinct3 i j k then tripleBit (f i) (g j) (h k) else 0)

/-- Fixing two distinct columns leaves exactly `n-2` possible third columns. -/
theorem extend_pair_count (n : Nat) (F : Nat → Nat → Nat) :
    sum3 n (fun i j k => if distinct3 i j k then F i j else 0) =
      (n-2) * sumN n (fun i => sumN n (fun j => if i ≠ j then F i j else 0)) := by
  have hi : ∀ i, i < n → ∀ j, j < n →
      sumN n (fun k => if distinct3 i j k then F i j else 0) =
        (n-2) * (if i ≠ j then F i j else 0) := by
    intro i hi j hj
    by_cases hij : i = j
    · subst j
      simp [distinct3]
    · have he : (fun k => if distinct3 i j k then F i j else 0) =
          (fun k => if k = i ∨ k = j then 0 else F i j) := by
        funext k
        by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [distinct3] <;> omega
      rw [he, sumN_erase_two n i j (F i j) hi hj hij]
      simp [hij]
  unfold sum3
  calc
    _ = sumN n (fun i => sumN n (fun j => (n-2) *
          (if i ≠ j then F i j else 0))) := by
      apply sumN_congr
      intro i hi'
      apply sumN_congr
      intro j hj
      exact hi i hi' j hj
    _ = _ := by simp only [sumN_mul_left]

/-- Extension count for the first and third rows. -/
theorem extend_pair_count13 (n : Nat) (F : Nat → Nat → Nat) :
    sum3 n (fun i j k => if distinct3 i j k then F i k else 0) =
      (n-2) * sumN n (fun i => sumN n (fun k => if i ≠ k then F i k else 0)) := by
  rw [sum3_swap23]
  have he : sum3 n (fun i j k => if distinct3 i k j then F i j else 0) =
      sum3 n (fun i j k => if distinct3 i j k then F i j else 0) := by
    apply sum3_congr
    intro i j k _ _ _
    have hd : distinct3 i k j ↔ distinct3 i j k := by simp [distinct3]; omega
    simp [hd]
  rw [he]
  exact extend_pair_count n F

/-- Extension count for the second and third rows. -/
theorem extend_pair_count23 (n : Nat) (F : Nat → Nat → Nat) :
    sum3 n (fun i j k => if distinct3 i j k then F j k else 0) =
      (n-2) * sumN n (fun j => sumN n (fun k => if j ≠ k then F j k else 0)) := by
  rw [sum3_swap12]
  have he : sum3 n (fun i j k => if distinct3 j i k then F i k else 0) =
      sum3 n (fun i j k => if distinct3 i j k then F i k else 0) := by
    apply sum3_congr
    intro i j k _ _ _
    have hd : distinct3 j i k ↔ distinct3 i j k := by simp [distinct3]; omega
    simp [hd]
  rw [he]
  exact extend_pair_count13 n F

/-- Number of three-edge matchings, with the rows distinguished. -/
theorem all_triples_count (n : Nat) :
    sum3 n (fun i j k => if distinct3 i j k then 1 else 0) =
      n * (n-1) * (n-2) := by
  rw [extend_pair_count]
  have hi : ∀ i, i < n → sumN n (fun j => if i ≠ j then 1 else 0) = n-1 := by
    intro i hi
    have he : (fun j => if i ≠ j then 1 else 0) =
        (fun j => if j = i then 0 else 1) := by
      funext j
      by_cases hj : j = i <;> simp_all <;> omega
    rw [he, sumN_erase_one n i 1 hi]
    simp
  have hsum := sumN_congr hi
  rw [hsum, sumN_const]
  simp [Nat.mul_comm, Nat.mul_assoc]

/-- Exact double count for every number of columns and every binary coloring.
    There is no sampled-coloring or finite-range hypothesis. -/
theorem matching_identity (n : Nat) (f g h : Nat → Bool) :
    (n-2) * monoPairs n f g h =
      n * (n-1) * (n-2) + 2 * monoTriples n f g h := by
  have hpoint : sum3 n (fun i j k =>
      (if distinct3 i j k then eqBit (f i) (g j) else 0) +
      (if distinct3 i j k then eqBit (f i) (h k) else 0) +
      (if distinct3 i j k then eqBit (g j) (h k) else 0)) =
      sum3 n (fun i j k => (if distinct3 i j k then 1 else 0) +
        2 * (if distinct3 i j k then tripleBit (f i) (g j) (h k) else 0)) := by
    apply sum3_congr
    intro i j k _ _ _
    by_cases hd : distinct3 i j k
    · simp only [ite_eq_left hd]
      exact binary_triple_identity (f i) (g j) (h k)
    · simp [hd]
  rw [sum3_add, sum3_add, sum3_add, sum3_mul_left,
    extend_pair_count, extend_pair_count13, extend_pair_count23,
    all_triples_count] at hpoint
  simpa only [monoPairs, pairCount, monoTriples, Nat.mul_add] using hpoint

#print axioms matching_identity

end Erdos278TwoLayer

import Lean

/-!
# Two-color matching counts for K_{3,b}

The three rows are distinguished. A pair is represented in increasing row order,
and a triple by its three column coordinates. Thus every unordered matching is
counted once. Columns are natural indices strictly below b.

This independently written file formalizes the counting core behind the written
two-layer variant of Erdos #278. Cylinder refinement, inclusion-exclusion for
arbitrary endpoint labels, and the CRT density transport are separate obligations.
The initial source was prepared during a workspace outage; its verification
status is determined by the exact-head CI and axiom audit, not this comment.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos278K3b

/-- The sum over natural indices 0,...,n-1. -/
def finiteSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finiteSum n f + f n

@[simp] theorem finiteSum_zero (n : Nat) : finiteSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finiteSum, ih]

theorem finiteSum_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ k, k < n → f k = g k) : finiteSum n f = finiteSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finiteSum]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem finiteSum_add (n : Nat) (f g : Nat → Nat) :
    finiteSum n (fun k => f k + g k) = finiteSum n f + finiteSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [finiteSum, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem finiteSum_mul (n a : Nat) (f : Nat → Nat) :
    finiteSum n (fun k => a * f k) = a * finiteSum n f := by
  induction n with
  | zero => simp [finiteSum]
  | succ n ih => simp [finiteSum, ih, Nat.mul_add]

theorem finiteSum_const (n a : Nat) : finiteSum n (fun _ => a) = n * a := by
  induction n with
  | zero => simp [finiteSum]
  | succ n ih => simp [finiteSum, ih, Nat.add_mul]

theorem finiteSum_comm (m n : Nat) (f : Nat → Nat → Nat) :
    finiteSum m (fun i => finiteSum n (f i)) =
      finiteSum n (fun j => finiteSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [finiteSum]
  | succ m ih => simp only [finiteSum, finiteSum_add, ih]

theorem finiteSum_single (n a : Nat) :
    finiteSum n (fun k => if a = k then 1 else 0) = if a < n then 1 else 0 := by
  induction n with
  | zero => simp [finiteSum]
  | succ n ih =>
    simp only [finiteSum, ih]
    by_cases hn : a < n
    · have hne : a ≠ n := by omega
      simp [hn, hne, show a < n + 1 by omega]
    · by_cases he : a = n
      · subst a
        simp
      · have hn' : ¬ a < n + 1 := by omega
        simp [hn, he, hn']

theorem finiteSum_avoid_one (n a : Nat) (ha : a < n) :
    finiteSum n (fun k => if a ≠ k then 1 else 0) = n - 1 := by
  have hp : ∀ k : Nat,
      (if a ≠ k then 1 else 0) + (if a = k then 1 else 0) = 1 := by
    intro k
    by_cases h : a = k <;> simp [h]
  have hs := finiteSum_congr (n := n) (fun k _ => hp k)
  rw [finiteSum_add, finiteSum_single, finiteSum_const] at hs
  simp only [if_pos ha, Nat.mul_one] at hs
  omega

theorem finiteSum_avoid_two (n a b : Nat) (ha : a < n) (hb : b < n)
    (hab : a ≠ b) :
    finiteSum n (fun k => if a ≠ k ∧ b ≠ k then 1 else 0) = n - 2 := by
  have hp : ∀ k : Nat,
      (if a ≠ k ∧ b ≠ k then 1 else 0) +
        (if a = k then 1 else 0) + (if b = k then 1 else 0) = 1 := by
    intro k
    by_cases h : a = k <;> by_cases h' : b = k <;> simp_all
  have hs := finiteSum_congr (n := n) (fun k _ => hp k)
  rw [finiteSum_add, finiteSum_add, finiteSum_single, finiteSum_single,
    finiteSum_const] at hs
  simp only [if_pos ha, if_pos hb, Nat.mul_one] at hs
  omega

/-- Monochromatic pairs between two specified rows, in their fixed row order. -/
def pairCount (b : Nat) (f g : Nat → Bool) : Nat :=
  finiteSum b (fun i => finiteSum b (fun j =>
    if i ≠ j ∧ f i = g j then 1 else 0))

/-- Sum a weight over matchings containing an edge in each of the three rows. -/
def tripleSum (b : Nat) (w : Nat → Nat → Nat → Nat) : Nat :=
  finiteSum b (fun i => finiteSum b (fun j => finiteSum b (fun k =>
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then w i j k else 0)))

/-- All monochromatic two-edge matchings, counted once by the row pair. -/
def monoPairs (b : Nat) (f g h : Nat → Bool) : Nat :=
  pairCount b f g + pairCount b f h + pairCount b g h

/-- All monochromatic three-edge matchings, counted once in fixed row order. -/
def monoTriples (b : Nat) (f g h : Nat → Bool) : Nat :=
  tripleSum b (fun i j k => if f i = g j ∧ g j = h k then 1 else 0)

theorem binary_triangle (a b c : Bool) :
    (if a = b then (1 : Nat) else 0) + (if a = c then 1 else 0) +
      (if b = c then 1 else 0) =
    1 + 2 * (if a = b ∧ b = c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

theorem tripleSum_add (b : Nat) (w v : Nat → Nat → Nat → Nat) :
    tripleSum b (fun i j k => w i j k + v i j k) =
      tripleSum b w + tripleSum b v := by
  simp only [tripleSum, ← finiteSum_add]
  apply finiteSum_congr
  intro i _hi
  apply finiteSum_congr
  intro j _hj
  apply finiteSum_congr
  intro k _hk
  split <;> simp_all

theorem tripleSum_mul (b a : Nat) (w : Nat → Nat → Nat → Nat) :
    tripleSum b (fun i j k => a * w i j k) = a * tripleSum b w := by
  simp only [tripleSum, ← finiteSum_mul]
  apply finiteSum_congr
  intro i _hi
  apply finiteSum_congr
  intro j _hj
  apply finiteSum_congr
  intro k _hk
  split <;> simp_all

theorem tripleSum_swap_first (b : Nat) (w : Nat → Nat → Nat → Nat) :
    tripleSum b w = tripleSum b (fun i j k => w j i k) := by
  simp only [tripleSum]
  rw [finiteSum_comm]
  apply finiteSum_congr
  intro i _hi
  apply finiteSum_congr
  intro j _hj
  apply finiteSum_congr
  intro k _hk
  simp [ne_comm, and_assoc, and_comm, and_left_comm]

theorem tripleSum_swap_last (b : Nat) (w : Nat → Nat → Nat → Nat) :
    tripleSum b w = tripleSum b (fun i j k => w i k j) := by
  simp only [tripleSum]
  apply finiteSum_congr
  intro i _hi
  rw [finiteSum_comm]
  apply finiteSum_congr
  intro j _hj
  apply finiteSum_congr
  intro k _hk
  simp [ne_comm, and_assoc, and_comm, and_left_comm]

/-- Each two-edge matching extends to a three-edge matching in b-2 ways. -/
theorem tripleSum_first_two (b : Nat) (w : Nat → Nat → Nat) :
    tripleSum b (fun i j _ => w i j) =
      (b - 2) * finiteSum b (fun i => finiteSum b (fun j =>
        if i ≠ j then w i j else 0)) := by
  simp only [tripleSum, ← finiteSum_mul]
  apply finiteSum_congr
  intro i hi
  apply finiteSum_congr
  intro j hj
  by_cases hij : i = j
  · subst j
    simp
  · have heq : (fun k => if i ≠ j ∧ i ≠ k ∧ j ≠ k then w i j else 0) =
        (fun k => w i j * (if i ≠ k ∧ j ≠ k then 1 else 0)) := by
      funext k
      by_cases h : i ≠ k ∧ j ≠ k <;> simp [hij, h]
    rw [heq, finiteSum_mul, finiteSum_avoid_two b i j hi hj hij]
    simp [hij, Nat.mul_comm]

theorem tripleSum_pair_first (b : Nat) (f g : Nat → Bool) :
    tripleSum b (fun i j _ => if f i = g j then 1 else 0) =
      (b - 2) * pairCount b f g := by
  rw [tripleSum_first_two]
  unfold pairCount
  congr 1
  apply finiteSum_congr
  intro i _hi
  apply finiteSum_congr
  intro j _hj
  by_cases h : i = j <;> by_cases h' : f i = g j <;> simp_all

theorem tripleSum_pair_outer (b : Nat) (f h : Nat → Bool) :
    tripleSum b (fun i _ k => if f i = h k then 1 else 0) =
      (b - 2) * pairCount b f h := by
  rw [tripleSum_swap_last b (fun i _ k => if f i = h k then 1 else 0)]
  exact tripleSum_pair_first b f h

theorem tripleSum_pair_last (b : Nat) (g h : Nat → Bool) :
    tripleSum b (fun _ j k => if g j = h k then 1 else 0) =
      (b - 2) * pairCount b g h := by
  rw [tripleSum_swap_first b (fun _ j k => if g j = h k then 1 else 0)]
  exact tripleSum_pair_outer b g h

theorem tripleSum_one (b : Nat) :
    tripleSum b (fun _ _ _ => 1) = b * (b - 1) * (b - 2) := by
  rw [tripleSum_first_two]
  have hp : finiteSum b (fun i => finiteSum b (fun j => if i ≠ j then 1 else 0)) =
      b * (b - 1) := by
    calc
      _ = finiteSum b (fun _ => b - 1) := by
        apply finiteSum_congr
        intro i hi
        exact finiteSum_avoid_one b i hi
      _ = _ := finiteSum_const b (b - 1)
  rw [hp]
  simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- The exact binary-color identity, for every number of columns. -/
theorem matching_identity (b : Nat) (f g h : Nat → Bool) :
    (b - 2) * monoPairs b f g h =
      b * (b - 1) * (b - 2) + 2 * monoTriples b f g h := by
  have hp : (fun i j k => (if f i = g j then (1 : Nat) else 0) +
      (if f i = h k then 1 else 0) + (if g j = h k then 1 else 0)) =
      (fun i j k => 1 + 2 * (if f i = g j ∧ g j = h k then 1 else 0)) := by
    funext i j k
    exact binary_triangle (f i) (g j) (h k)
  have hs := congrArg (tripleSum b) hp
  rw [tripleSum_add, tripleSum_add, tripleSum_add, tripleSum_pair_first,
    tripleSum_pair_outer, tripleSum_pair_last, tripleSum_one, tripleSum_mul] at hs
  simpa only [monoPairs, monoTriples, Nat.mul_add] using hs

/-- At least b(b-1) monochromatic two-edge matchings are unavoidable. -/
theorem monoPairs_lower (b : Nat) (hb : 3 ≤ b) (f g h : Nat → Bool) :
    b * (b - 1) ≤ monoPairs b f g h := by
  have hs := matching_identity b f g h
  have hp : 0 < b - 2 := by omega
  have hm : (b - 2) * (b * (b - 1)) ≤ (b - 2) * monoPairs b f g h := by
    rw [Nat.mul_comm (b - 2) (b * (b - 1))]
    omega
  exact Nat.le_of_mul_le_mul_left hm hp

/-- The pair penalty pays any triple credit with t(b-2) <= 2d. -/
theorem weighted_pair_defect (b d t : Nat) (hb : 3 ≤ b)
    (hdt : t * (b - 2) ≤ 2 * d) (f g h : Nat → Bool) :
    b * (b - 1) * d + t * monoTriples b f g h ≤ d * monoPairs b f g h := by
  let e := monoPairs b f g h - b * (b - 1)
  have hl := monoPairs_lower b hb f g h
  have hem : monoPairs b f g h = b * (b - 1) + e := by
    dsimp [e]
    omega
  have he : (b - 2) * e = 2 * monoTriples b f g h := by
    have hs := matching_identity b f g h
    rw [hem, Nat.mul_add, Nat.mul_comm (b - 2) (b * (b - 1))] at hs
    omega
  have hm := Nat.mul_le_mul_right e hdt
  have hleft : (t * (b - 2)) * e = 2 * (t * monoTriples b f g h) := by
    rw [Nat.mul_assoc, he]
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hleft, Nat.mul_assoc] at hm
  have hcredit : t * monoTriples b f g h ≤ d * e := by omega
  rw [hem, Nat.mul_add, Nat.mul_comm d (b * (b - 1))]
  omega

/-- The matching-polynomial numerator after using common denominator d^3. -/
def uniformNumerator (b d : Nat) (f g h : Nat → Bool) : Int :=
  Int.ofNat (3 * b * d * d) - Int.ofNat (d * monoPairs b f g h) +
    Int.ofNat (monoTriples b f g h)

/-- Upper bound for the matching polynomial; geometric transport is separate. -/
theorem uniformNumerator_le (b d : Nat) (hb : 3 ≤ b) (hd : b - 2 ≤ 2 * d)
    (f g h : Nat → Bool) :
    uniformNumerator b d f g h ≤
      Int.ofNat (3 * b * d * d) - Int.ofNat (b * (b - 1) * d) := by
  have hw := weighted_pair_defect b d 1 hb (by simpa using hd) f g h
  simp only [Nat.one_mul] at hw
  unfold uniformNumerator
  omega

theorem pairCount_same (b : Nat) (v : Bool) :
    pairCount b (fun _ => v) (fun _ => v) = b * (b - 1) := by
  unfold pairCount
  have he : (fun i => finiteSum b (fun j =>
      if i ≠ j ∧ v = v then 1 else 0)) =
      (fun i => finiteSum b (fun j => if i ≠ j then 1 else 0)) := by
    funext i
    apply finiteSum_congr
    intro j _hj
    by_cases hij : i = j <;> simp [hij]
  rw [he]
  calc
    _ = finiteSum b (fun _ => b - 1) := by
      apply finiteSum_congr
      intro i hi
      exact finiteSum_avoid_one b i hi
    _ = _ := finiteSum_const b (b - 1)

theorem pairCount_false_true (b : Nat) :
    pairCount b (fun _ => false) (fun _ => true) = 0 := by
  simp [pairCount]

/-- One row has one color and two rows the other color: the pair bound is attained. -/
theorem monoPairs_row_split (b : Nat) :
    monoPairs b (fun _ => false) (fun _ => true) (fun _ => true) = b * (b - 1) := by
  simp only [monoPairs, pairCount_false_true, pairCount_same, Nat.zero_add]

theorem monoTriples_row_split (b : Nat) :
    monoTriples b (fun _ => false) (fun _ => true) (fun _ => true) = 0 := by
  simp [monoTriples, tripleSum]

/-- The uniform matching-polynomial upper bound is attained by the row split. -/
theorem uniformNumerator_row_split (b d : Nat) :
    uniformNumerator b d (fun _ => false) (fun _ => true) (fun _ => true) =
      Int.ofNat (3 * b * d * d) - Int.ofNat (b * (b - 1) * d) := by
  simp [uniformNumerator, monoPairs_row_split, monoTriples_row_split, Nat.mul_comm]

/-- Give the two columns different colors, consistently across rows. -/
def columnColor (j : Nat) : Bool := j == 0

/-- The positive pair-defect conclusion fails at b=2. -/
theorem two_column_falsifier :
    monoPairs 2 columnColor columnColor columnColor = 0 ∧
    monoTriples 2 columnColor columnColor columnColor = 0 ∧
    ¬ (2 * (2 - 1) ≤ monoPairs 2 columnColor columnColor columnColor) := by
  decide

/-- Three different colors invalidate the local binary triangle identity. -/
theorem three_color_falsifier :
    (if (0 : Nat) = 1 then (1 : Nat) else 0) +
      (if (0 : Nat) = 2 then 1 else 0) +
      (if (1 : Nat) = 2 then 1 else 0) = 0 ∧
    ¬ ((if (0 : Nat) = 1 then (1 : Nat) else 0) +
      (if (0 : Nat) = 2 then 1 else 0) +
      (if (1 : Nat) = 2 then 1 else 0) =
      1 + 2 * (if (0 : Nat) = 1 ∧ (1 : Nat) = 2 then 1 else 0)) := by
  decide

#print axioms matching_identity
#print axioms monoPairs_lower
#print axioms weighted_pair_defect
#print axioms uniformNumerator_le
#print axioms monoPairs_row_split
#print axioms monoTriples_row_split
#print axioms uniformNumerator_row_split
#print axioms two_column_falsifier
#print axioms three_color_falsifier

end Erdos278K3b

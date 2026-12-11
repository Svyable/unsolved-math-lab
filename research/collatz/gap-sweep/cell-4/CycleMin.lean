import Init

/-!
# Cell 4 — cycle-side constraints for the PP-0008 Collatz gap

Cycle-side constraints on the least element of a nontrivial Collatz cycle,
via the coalescence / one-halving-collapse machinery of PP-0008.

Sources (read firsthand):
- `Svyable/postprint` commit `6cce04ff` (arbitrary-climb coalescence, PR #12).
- `Svyable/postprint` commit `723090fa` (one-halving collapse + bridge, PR #12).

This file proves the DESCENT half of that machinery transferred to cycle
minima. The MEETING half does not transfer (see `SPEC.md` §4 for the bottled
obstruction); nothing here claims otherwise.

Conventions (matching the PP-0008 notes; the coordinator's
`~/workspace/collatz/pp0008-cert/Coalescence.lean` certifies identity A
itself and is NOT duplicated here — only the tiny shared definitions
`collatzT` / `iter` and the standard climb helper are reproduced so this
file is self-contained and builds standalone):
- `collatzT` is the shortcut map: `n / 2` for even `n`, `(3 * n + 1) / 2`
  for odd `n`, on `Nat`.
- `CycleMin n` means `n` is odd, `n > 1`, periodic under `collatzT`, and
  minimal over its forward orbit: every iterate is `≥ n`. The least element
  of any nontrivial cycle satisfies `CycleMin` (the trivial cycle is `{1,2}`,
  whose odd point is `1`).

Lean 4.36.0, core only (no Mathlib dependency), exit 0, zero `sorry`,
standard axioms only. NOTE: this environment's Lean toolchains do not
recognise the `lemma` keyword, so everything is stated with `theorem`.
This is a constraint package (reduction input), NOT a solution of Collatz
and NOT a Palomar submission.
-/

/-! ## Basic definitions -/

/-- The shortcut Collatz map. -/
def collatzT (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iteration of a function on `Nat`, by recursion on the count. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem iter_zero (f : Nat → Nat) (x : Nat) : iter f 0 x = x := rfl

theorem iter_succ (f : Nat → Nat) (k x : Nat) :
    iter f (k + 1) x = f (iter f k x) := rfl

theorem iter_two (f : Nat → Nat) (x : Nat) : iter f 2 x = f (f x) := rfl

theorem iter_three (f : Nat → Nat) (x : Nat) :
    iter f 3 x = f (f (f x)) := rfl

theorem iter_add (f : Nat → Nat) (m n x : Nat) :
    iter f (m + n) x = iter f m (iter f n x) := by
  induction m with
  | zero => rw [Nat.zero_add, iter_zero]
  | succ m ih =>
    have h1 : m + 1 + n = (m + n) + 1 := by omega
    rw [h1, iter_succ, ih, iter_succ]

/-- Least element of a nontrivial cycle: odd, `> 1`, periodic, minimal over
its forward orbit. -/
def CycleMin (n : Nat) : Prop :=
  n % 2 = 1 ∧ 1 < n ∧ (∃ k, 0 < k ∧ iter collatzT k n = n) ∧
    ∀ j : Nat, n ≤ iter collatzT j n

/-! ## Shortcut-step lemmas -/

theorem collatzT_of_even {n : Nat} (h : n % 2 = 0) : collatzT n = n / 2 := by
  simp [collatzT, h]

theorem collatzT_of_odd {n : Nat} (h : n % 2 = 1) : collatzT n = (3 * n + 1) / 2 := by
  simp [collatzT, h]

/-- One climb-1 step: if `z ≡ 1 (mod 4)` then two shortcut steps give
`(3z+1)/4`. -/
theorem iter_two_of_one_mod_four {z : Nat} (hz : z % 4 = 1) :
    iter collatzT 2 z = (3 * z + 1) / 4 := by
  have h1 : z % 2 = 1 := by omega
  have h2 : (3 * z + 1) / 2 % 2 = 0 := by omega
  rw [iter_two, collatzT_of_odd h1, collatzT_of_even h2]
  omega

/-! ## Master descent lemma (C1) and first climb (C0) -/

/-- C1: any odd iterate `z ≡ 1 (mod 4)` of a cycle minimum satisfies
`4n ≤ 3z + 1`, i.e. `z ≥ (4n-1)/3`. Otherwise `T²(z) = (3z+1)/4 < n` would
be an iterate below `n`. -/
theorem cycleMin_climb_one_bound {n : Nat} (hn : CycleMin n) (j : Nat)
    (hj : (iter collatzT j n) % 4 = 1) :
    4 * n ≤ 3 * (iter collatzT j n) + 1 := by
  obtain ⟨-, -, -, hmin⟩ := hn
  have h2 := hmin (j + 2)
  rw [show j + 2 = 2 + j from by omega, iter_add,
    iter_two_of_one_mod_four hj] at h2
  omega

/-- C0: a cycle minimum is `≡ 3 (mod 4)`; its first climb has length `≥ 2`. -/
theorem cycleMin_mod_four {n : Nat} (hn : CycleMin n) : n % 4 = 3 := by
  obtain ⟨hodd, h1, -, hmin⟩ := hn
  by_cases hne : n % 4 = 3
  · exact hne
  · have h41 : n % 4 = 1 := by omega
    have h2 := hmin 2
    rw [iter_two_of_one_mod_four h41] at h2
    omega

/-! ## Block lemmas -/

/-- A `(2,1)` block: `n ≡ 11 (mod 16)` gives `T³(n) = (9n+5)/8`. -/
theorem block21 {n : Nat} (hn : n % 16 = 11) :
    iter collatzT 3 n = (9 * n + 5) / 8 := by
  have h1 : n % 2 = 1 := by omega
  have h2 : (3 * n + 1) / 2 % 2 = 1 := by omega
  have h3 : (3 * ((3 * n + 1) / 2) + 1) / 2 % 2 = 0 := by omega
  rw [iter_three, collatzT_of_odd h1, collatzT_of_odd h2, collatzT_of_even h3]
  omega

/-- A `(3,1)` block: `n = 8u-1` with `u` odd gives `T⁴(n) = (27u-1)/2`. -/
theorem block31 {u : Nat} (hu : u % 2 = 1) :
    iter collatzT 4 (8 * u - 1) = (27 * u - 1) / 2 := by
  have h1 : (8 * u - 1) % 2 = 1 := by omega
  have h2 : (3 * (8 * u - 1) + 1) / 2 % 2 = 1 := by omega
  have h3 : (3 * ((3 * (8 * u - 1) + 1) / 2) + 1) / 2 % 2 = 1 := by omega
  have h4 : (3 * ((3 * ((3 * (8 * u - 1) + 1) / 2) + 1) / 2) + 1) / 2 % 2 = 0 := by
    omega
  rw [show (4 : Nat) = 3 + 1 from rfl, iter_succ, iter_three,
    collatzT_of_odd h1, collatzT_of_odd h2, collatzT_of_odd h3,
    collatzT_of_even h4]
  omega

/-! ## Residue eliminations (C5, C6) -/

/-- C6 (`ℓ = 1`): `n ≡ 11 (mod 32)` gives `T⁵(n) = (27n+23)/32 < n`.
The G-chain exit valuation 1 is excluded by descent for short chains. -/
theorem five_of_11_mod_32 {n : Nat} (hn : n % 32 = 11) :
    iter collatzT 5 n = (27 * n + 23) / 32 ∧ iter collatzT 5 n < n := by
  have hb := block21 (show n % 16 = 11 by omega)
  have hz4 : ((9 * n + 5) / 8) % 4 = 1 := by omega
  have h5 : iter collatzT 5 n = (27 * n + 23) / 32 := by
    rw [show (5 : Nat) = 2 + 3 from rfl, iter_add, hb,
      iter_two_of_one_mod_four hz4]
    omega
  exact ⟨h5, by omega⟩

/-- C6 as a cycle constraint: no cycle minimum is `≡ 11 (mod 32)`. -/
theorem cycleMin_not_11_mod_32 {n : Nat} (hn : CycleMin n) : n % 32 ≠ 11 := by
  intro h
  obtain ⟨-, -, -, hmin⟩ := hn
  obtain ⟨h5, hlt⟩ := five_of_11_mod_32 h
  have := hmin 5
  omega

/-- C5: `n ≡ 123 (mod 256)` gives `T⁸(n) = (243n+319)/256 < n`
(two consecutive `(2,1)` blocks, exit `z ≡ 1 (mod 4)`). -/
theorem eight_of_123_mod_256 {n : Nat} (hn : n % 256 = 123) :
    iter collatzT 8 n = (243 * n + 319) / 256 ∧ iter collatzT 8 n < n := by
  have h16 : n % 16 = 11 := by omega
  have hb1 := block21 h16
  have hy16 : ((9 * n + 5) / 8) % 16 = 11 := by omega
  have hb2 := block21 hy16
  have h6 : iter collatzT 6 n = (81 * n + 85) / 64 := by
    rw [show (6 : Nat) = 3 + 3 from rfl, iter_add, hb1, hb2]
    omega
  have hz4 : ((81 * n + 85) / 64) % 4 = 1 := by omega
  have h8 : iter collatzT 8 n = (243 * n + 319) / 256 := by
    rw [show (8 : Nat) = 2 + 6 from rfl, iter_add, h6,
      iter_two_of_one_mod_four hz4]
    omega
  exact ⟨h8, by omega⟩

/-- C5 as a cycle constraint: no cycle minimum is `≡ 123 (mod 256)`. -/
theorem cycleMin_not_123_mod_256 {n : Nat} (hn : CycleMin n) :
    n % 256 ≠ 123 := by
  intro h
  obtain ⟨-, -, -, hmin⟩ := hn
  obtain ⟨h8, hlt⟩ := eight_of_123_mod_256 h
  have := hmin 8
  omega

/-! ## Small-`r` collapse heights (C4) -/

/-- C4 (`r = 2`): if `h = v₂(3u-1) ≥ 4` (i.e. `16 ∣ 3u-1`) then
`T⁵(n) = (27u-1)/8 < n` for `n = 4u-1`. One `(1,1)` block after `y₀`. -/
theorem r2_h4_descent {u : Nat} (hu : u % 2 = 1) (hu4 : u % 4 = 3)
    (hh : 16 ∣ 3 * u - 1) :
    iter collatzT 5 (4 * u - 1) = (27 * u - 1) / 8 ∧
      (27 * u - 1) / 8 < 4 * u - 1 := by
  have hn16 : (4 * u - 1) % 16 = 11 := by omega
  have hb := block21 hn16
  have hy4 : ((9 * (4 * u - 1) + 5) / 8) % 4 = 1 := by omega
  have h5 : iter collatzT 5 (4 * u - 1) = (27 * u - 1) / 8 := by
    rw [show (5 : Nat) = 2 + 3 from rfl, iter_add, hb,
      iter_two_of_one_mod_four hy4]
    omega
  exact ⟨h5, by omega⟩

/-- C4 as a cycle constraint: for a cycle minimum with first climb `r = 2`,
`h ≤ 3`. -/
theorem cycleMin_r2_h_le_three {u : Nat} (hn : CycleMin (4 * u - 1))
    (hu : u % 2 = 1) (hu4 : u % 4 = 3) : ¬ 16 ∣ 3 * u - 1 := by
  intro hh
  obtain ⟨-, -, -, hmin⟩ := hn
  obtain ⟨h5, hlt⟩ := r2_h4_descent hu hu4 hh
  have := hmin 5
  omega

/-- C4 (`r = 3`): if `h = v₂(9u-1) ≥ 6` (i.e. `64 ∣ 9u-1`) then
`T⁸(n) = (243u+5)/32 < n` for `n = 8u-1`. Two `(1,1)` blocks after `y₀`. -/
theorem r3_h6_descent {u : Nat} (hu : u % 2 = 1) (hu4 : u % 4 = 1)
    (hh : 64 ∣ 9 * u - 1) :
    iter collatzT 8 (8 * u - 1) = (243 * u + 5) / 32 ∧
      (243 * u + 5) / 32 < 8 * u - 1 := by
  have hb := block31 hu
  have hy032 : ((27 * u - 1) / 2) % 32 = 1 := by omega
  have hy04 : ((27 * u - 1) / 2) % 4 = 1 := by omega
  have hy1 : iter collatzT 2 ((27 * u - 1) / 2) =
      (3 * ((27 * u - 1) / 2) + 1) / 4 := iter_two_of_one_mod_four hy04
  have hy14 : ((3 * ((27 * u - 1) / 2) + 1) / 4) % 4 = 1 := by omega
  have h8 : iter collatzT 8 (8 * u - 1) = (243 * u + 5) / 32 := by
    rw [show (8 : Nat) = 2 + 6 from rfl, iter_add,
      show (6 : Nat) = 2 + 4 from rfl, iter_add, hb, hy1,
      iter_two_of_one_mod_four hy14]
    omega
  exact ⟨h8, by omega⟩

/-- C4 as a cycle constraint: for a cycle minimum with first climb `r = 3`,
`h ≤ 5`. -/
theorem cycleMin_r3_h_le_five {u : Nat} (hn : CycleMin (8 * u - 1))
    (hu : u % 2 = 1) (hu4 : u % 4 = 1) : ¬ 64 ∣ 9 * u - 1 := by
  intro hh
  obtain ⟨-, -, -, hmin⟩ := hn
  obtain ⟨h8, hlt⟩ := r3_h6_descent hu hu4 hh
  have := hmin 8
  omega

/-! ## First-block `(r,g)` table (C2) -/

/-- Arithmetic core of C2: if `2^g * (2^r * u - 1) ≤ 3^r * u - 1` (i.e. the
next odd point `y₀` is `≥ n`) then `2^(r+g) ≤ 3^r` or
`2^g * (2^r - 1) ≤ 3^r - 1`. Stated in general form over `A B C u`. -/
theorem first_block_bound_aux {A B C u : Nat} (hA : 1 ≤ A) (hu : 1 ≤ u)
    (h : B * (A * u - 1) ≤ C * u - 1) :
    A * B ≤ C ∨ B * (A - 1) ≤ C - 1 := by
  have hdist : B * (A - 1) = A * B - B := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm B A]
  by_cases hcase : A * B ≤ C
  · exact Or.inl hcase
  · right
    have hAB : B ≤ A * B := by
      rcases Nat.eq_zero_or_pos B with hB | hB
      · rw [hB]; simp
      · calc B = 1 * B := by rw [Nat.one_mul]
          _ ≤ A * B := Nat.mul_le_mul_right B hA
    -- Case split on `C = 0`: then `A = 1` follows from `h`, and the goal
    -- is `B * 0 ≤ 0`.
    by_cases hC0 : C = 0
    · subst hC0
      have hB1 : 1 ≤ B := by
        rcases Nat.eq_zero_or_pos B with hB | hB
        · rw [hB] at hcase; simp at hcase
        · exact hB
      have hzero : B * (A * u - 1) = 0 := by omega
      have hAu : A * u = 1 := by
        rcases Nat.mul_eq_zero.mp hzero with h1 | h1
        · omega
        · have hpos : 0 < A * u := Nat.mul_pos (by omega) (by omega)
          omega
      have hA1 : A = 1 := by
        have hle : A ≤ A * u := Nat.le_mul_of_pos_right A (by omega : 0 < u)
        omega
      rw [hA1]
      simp
    · have hC1 : 1 ≤ C := by omega
      have hBu : B * (A * u - 1) = (A * B) * u - B := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        congr 1
        rw [← Nat.mul_assoc, Nat.mul_comm B A]
      rw [hBu] at h
      have hX : (A * B) * u ≤ C * u + (B - 1) := by
        have h1 : 1 ≤ C * u := Nat.mul_pos (by omega) (by omega)
        have hXB : B ≤ (A * B) * u := by
          calc B ≤ A * B := hAB
            _ ≤ (A * B) * u := Nat.le_mul_of_pos_right _ (by omega : 0 < u)
        omega
      have hsub : (A * B - C) * u ≤ B - 1 := by
        have h2 : (A * B - C) * u = (A * B) * u - C * u := by
          rw [Nat.mul_sub_right_distrib]
        omega
      have hle : A * B - C ≤ (A * B - C) * u :=
        Nat.le_mul_of_pos_right _ (by omega : 0 < u)
      rw [hdist]
      omega

/-- `3^k` is odd. -/
theorem odd_pow_three (k : Nat) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ihk =>
    have h2 : (3 : Nat) ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
    rw [h2, Nat.mul_mod, ihk]

/-- `(2M - 1) % 2 = 1` for `M ≥ 1`. -/
theorem two_mul_sub_one_mod_two {M : Nat} (hM : 1 ≤ M) :
    (2 * M - 1) % 2 = 1 := by omega

/-- Climb helper: `k ≤ r` odd steps from `2^r * u - 1` give
`2^(r-k) * (3^k * u) - 1`. (Standard; also in the coordinator's file.) -/
theorem climb_iter {r u k : Nat} (hk : k ≤ r) (hu : u % 2 = 1) :
    iter collatzT k (2 ^ r * u - 1) = 2 ^ (r - k) * (3 ^ k * u) - 1 := by
  induction k with
  | zero =>
    rw [Nat.sub_zero, Nat.pow_zero, Nat.one_mul, iter_zero]
  | succ k ih =>
    have hk' : k ≤ r := by omega
    have h3k : (3 ^ k) % 2 = 1 := odd_pow_three k
    have hodd : (3 ^ k * u) % 2 = 1 := by
      rw [Nat.mul_mod, h3k, hu]
    rw [iter_succ, ih hk']
    have hpow : 2 ^ (r - k) = 2 * 2 ^ (r - k - 1) :=
      calc 2 ^ (r - k) = 2 ^ ((r - k - 1) + 1) :=
            congrArg (fun e => (2 : Nat) ^ e) (by omega)
        _ = 2 ^ (r - k - 1) * 2 := Nat.pow_succ 2 (r - k - 1)
        _ = 2 * 2 ^ (r - k - 1) := Nat.mul_comm _ _
    have hP : 2 ^ (r - k) * (3 ^ k * u) =
        2 * (2 ^ (r - k - 1) * (3 ^ k * u)) := by
      rw [hpow]; ac_rfl
    have hodd2 : (2 ^ (r - k) * (3 ^ k * u) - 1) % 2 = 1 := by
      rw [hP]
      exact two_mul_sub_one_mod_two
        (Nat.mul_pos (Nat.pow_pos (by omega))
          (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)))
    have hQ : 2 ^ (r - k - 1) * (3 * (3 ^ k * u)) =
        3 * (2 ^ (r - k - 1) * (3 ^ k * u)) := by ac_rfl
    have hstep : collatzT (2 ^ (r - k) * (3 ^ k * u) - 1) =
        2 ^ (r - k - 1) * (3 * (3 ^ k * u)) - 1 := by
      rw [collatzT_of_odd hodd2, hP, hQ]
      omega
    rw [hstep]
    have hr : r - k - 1 = r - (k + 1) := by omega
    have h3 : 3 * (3 ^ k * u) = 3 ^ (k + 1) * u := by
      have h2 : (3 : Nat) ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
      rw [h2]; ac_rfl
    rw [hr, h3]

/-- Halving helper: if `2^g ∣ e` then `g` shortcut steps halve `e` by `2^g`. -/
theorem halve_iter {e g : Nat} (hdiv : 2 ^ g ∣ e) :
    iter collatzT g e = e / 2 ^ g := by
  induction g with
  | zero => rw [Nat.pow_zero, Nat.div_one, iter_zero]
  | succ g ih =>
    have hdiv' : 2 ^ g ∣ e := by
      obtain ⟨k, hk⟩ := hdiv
      refine ⟨2 * k, ?_⟩
      rw [hk, Nat.pow_succ, Nat.mul_assoc]
    have h2g : 0 < 2 ^ g := Nat.pow_pos (by omega)
    rw [iter_succ, ih hdiv']
    have heven : (e / 2 ^ g) % 2 = 0 := by
      obtain ⟨k, hk⟩ := hdiv
      have hq : e / 2 ^ g = 2 * k := by
        rw [hk, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ h2g]
      omega
    rw [collatzT_of_even heven, Nat.div_div_eq_div_mul]
    congr 1

/-- C2 as a cycle theorem: the first block `(r,g)` of a cycle minimum obeys
`2^(r+g) ≤ 3^r ∨ 2^g * (2^r - 1) ≤ 3^r - 1`. In particular `g = 1` for
`r ∈ {2,3}`, `g ≤ 2` for `r ∈ {4,5}`, `g ≤ 3` for `r ∈ {6,7,8}`. -/
theorem cycleMin_first_block {n r u g : Nat} (hn : CycleMin n)
    (hr : 1 ≤ r) (hu : u % 2 = 1) (hndef : n = 2 ^ r * u - 1)
    (hgdiv : 2 ^ g ∣ 3 ^ r * u - 1) :
    2 ^ (r + g) ≤ 3 ^ r ∨ 2 ^ g * (2 ^ r - 1) ≤ 3 ^ r - 1 := by
  have _ := hr
  obtain ⟨-, -, -, hmin⟩ := hn
  have hclimb : iter collatzT r (2 ^ r * u - 1) = 3 ^ r * u - 1 := by
    have h := climb_iter (r := r) (u := u) (k := r) (by omega) hu
    rw [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at h
    exact h
  have hhalf := halve_iter hgdiv
  have hiter : iter collatzT (r + g) n = (3 ^ r * u - 1) / 2 ^ g := by
    rw [show r + g = g + r from by omega, iter_add, hndef, hclimb, hhalf]
  have hle := hmin (r + g)
  rw [hiter] at hle
  have hmul : 2 ^ g * n ≤ 3 ^ r * u - 1 := by
    calc 2 ^ g * n ≤ 2 ^ g * ((3 ^ r * u - 1) / 2 ^ g) :=
          Nat.mul_le_mul_left _ hle
      _ = 3 ^ r * u - 1 := Nat.mul_div_cancel' hgdiv
  rw [hndef] at hmul
  have h2r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have haux := first_block_bound_aux (A := 2 ^ r) (B := 2 ^ g) (C := 3 ^ r)
    (u := u) h2r (by omega) hmul
  rcases haux with h | h
  · left
    rw [Nat.pow_add]
    exact h
  · exact Or.inr h

/-! ## Axiom audit -/

#print axioms cycleMin_mod_four
#print axioms cycleMin_climb_one_bound
#print axioms cycleMin_not_11_mod_32
#print axioms cycleMin_not_123_mod_256
#print axioms cycleMin_r2_h_le_three
#print axioms cycleMin_r3_h_le_five
#print axioms cycleMin_first_block

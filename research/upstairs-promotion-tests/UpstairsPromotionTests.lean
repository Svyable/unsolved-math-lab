/-!
# Upstairs promotion tests, Lean-certified core

The three auditable-now promotion tests from
`research/hofstadter-bridge/UPSTAIRS.md` (PR #81). Candidate analogy
only: no equivalence between the spectral (GRH), logical (ZFC), and
dynamical (Collatz) shadows is claimed anywhere here.

Core-only Lean (no Mathlib). What is certified here, exactly:

1. Character-sum test, finite skeleton. A fixed parity vector `v` for
   accelerated Collatz `T` satisfies the exact affine identity
   `2^|v| * T^|v| n = 3^o * n + b_v` whenever `n` has parity vector `v`
   (`affine_identity`, `affine_fst`), and parity vectors of length 4 are
   distinct on residues mod 16 (`parityVec_injective_mod16`). Hence an
   infinite endpoint-survivor prime family is exactly a prime arithmetic
   progression mod `2^k`; its character coefficients are
   `c_χ = conj(χ(a_v)) / φ(2^k)`. The mod-16 character table and
   orthogonality `Σ_χ conj(χ(a)) χ(b) = 8·[a = b]` are verified exactly
   over Gaussian integers (`orthogonality_mod16`), so every `c_χ ≠ 0`
   with `|c_χ| = 1/8` at `k = 4`. The analytic step (Dirichlet /
   explicit formula) is classical and is NOT formalized here.

2. Pressure roots, integer skeleton. `1 + 3^s = 2^(s+1)` at `s = 0, 1`
   and `2^(s+1) < 1 + 3^s` for every integer `s ≥ 2`
   (`pressure_gt_of_two_le`). The full real/complex root location
   (real roots exactly `{0,1}`, no roots in the open strip) is the
   strict-convexity argument in `README.md`; it is not formalized here.

3. Absoluteness encodings, Collatz side. `Collatz` is pinned as the
   `Π⁰₂` statement `∀ n ≥ 1, ∃ k, iter k n = 1` with decidable matrix
   (`matrix_decidable`), and the stopping form implies it
   (`stopping_imp_collatz`). The RH/GRH `Π⁰₁` certificate audit is in
   `README.md` and is not formalized here.

`#print axioms` at the end audits the dependency closure.
-/

namespace UpstairsPromotion

/-- Accelerated Collatz map. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n = T^k n`, recursing on the first step. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (T n)

theorem iter_add (a b n : Nat) : iter (a + b) n = iter b (iter a n) := by
  induction a generalizing n with
  | zero => simp only [Nat.zero_add, iter]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 from by omega]
    exact ih (T n)

theorem T_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ T n := by
  unfold T
  by_cases h : n % 2 = 0 <;> simp only [h, ↓reduceIte] <;> omega

theorem iter_pos (k : Nat) {n : Nat} (hn : 1 ≤ n) : 1 ≤ iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (T_pos hn)

/-! ## Test 1: parity vectors, affine identity, characters mod 16 -/

/-- Parity vector of length `k` (`true` = odd step). -/
def parityVec : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 = 1) :: parityVec k (T n)

/-- Parity vectors of length 4 separate residues mod 16: a fixed vector
is a single residue class mod `2^k` (checked at `k = 4`). -/
theorem parityVec_injective_mod16 :
    ∀ a ∈ List.range 16, ∀ b ∈ List.range 16,
      parityVec 4 a = parityVec 4 b → a = b := by decide

/-- Does `n` have parity vector `v`? -/
def parityMatch : List Bool → Nat → Bool
  | [], _ => true
  | b :: v, n => (decide (n % 2 = 1) == b) && parityMatch v (T n)

/-- Affine coefficients `(A, B)` with `2^|v| * T^|v| n = A * n + B`
on the parity class `v`. Reverse recursion on the first step. -/
def affine : List Bool → Nat × Nat
  | [] => (1, 0)
  | true :: v => ((affine v).1 * 3, (affine v).1 + 2 * (affine v).2)
  | false :: v => ((affine v).1, 2 * (affine v).2)

/-- The growth coefficient is exactly `3^o`, `o` = number of odd steps. -/
theorem affine_fst (v : List Bool) :
    (affine v).1 = 3 ^ (v.count true) := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b with
    | false =>
      show (affine v).1 = 3 ^ ((false :: v).count true)
      rw [ih]
      rfl
    | true =>
      show (affine v).1 * 3 = 3 ^ ((true :: v).count true)
      rw [ih]
      simp [Nat.pow_succ]

/-- Exact affine identity on a parity class. -/
theorem affine_identity (v : List Bool) (n : Nat)
    (h : parityMatch v n = true) :
    2 ^ v.length * iter v.length n = (affine v).1 * n + (affine v).2 := by
  induction v generalizing n with
  | nil => rfl
  | cons b v ih =>
    simp only [parityMatch, Bool.and_eq_true] at h
    obtain ⟨hb, htail⟩ := h
    have ih' := ih (T n) htail
    cases b with
    | false =>
      have hn : n % 2 = 0 := by
        simp only [beq_iff_eq, decide_eq_false_iff_not] at hb
        omega
      have hT : 2 * T n = n := by
        have hTn : T n = n / 2 := by simp [T, hn]
        rw [hTn]; omega
      show 2 ^ (v.length + 1) * iter (v.length + 1) n
          = (affine v).1 * n + 2 * (affine v).2
      have hmul : 2 * ((affine v).1 * T n) = (affine v).1 * n := by
        rw [← Nat.mul_left_comm, hT]
      have key : 2 * (2 ^ v.length * iter v.length (T n))
          = 2 * ((affine v).1 * T n + (affine v).2) := by rw [ih']
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ v.length) 2, Nat.mul_assoc]
      simp only [iter]
      omega
    | true =>
      have hn : n % 2 = 1 := by
        simp only [beq_iff_eq, decide_eq_true_eq] at hb
        exact hb
      have hT : 2 * T n = 3 * n + 1 := by
        have hTn : T n = (3 * n + 1) / 2 := by
          simp [T, show ¬ n % 2 = 0 by omega]
        rw [hTn]; omega
      show 2 ^ (v.length + 1) * iter (v.length + 1) n
          = (affine v).1 * 3 * n + ((affine v).1 + 2 * (affine v).2)
      have hmul : 2 * ((affine v).1 * T n)
          = (affine v).1 * 3 * n + (affine v).1 := by
        rw [← Nat.mul_left_comm, hT, Nat.left_distrib, ← Nat.mul_assoc,
          Nat.mul_one]
      have key : 2 * (2 ^ v.length * iter v.length (T n))
          = 2 * ((affine v).1 * T n + (affine v).2) := by rw [ih']
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ v.length) 2, Nat.mul_assoc]
      simp only [iter]
      omega

/-- Spot values: `101` is endpoint-infinite (`9 > 8`) but its length-2
prefix `10` already drops; `111` grows at every prefix. -/
theorem affine_spot :
    affine [true, false, true] = (9, 7)
      ∧ affine [true, true, true] = (27, 19)
      ∧ affine [true, true, false, true] = (27, 23) := by decide

/-- Discrete log mod 16: `a = (-1)^eps * 5^j`, returned as `(eps, j)`.
Only odd `a` occur; even inputs return `(0, 0)` and are never used. -/
def dlog16 : Nat → Nat × Nat
  | 1 => (0, 0)
  | 3 => (1, 3)
  | 5 => (0, 1)
  | 7 => (1, 2)
  | 9 => (0, 2)
  | 11 => (1, 1)
  | 13 => (0, 3)
  | 15 => (1, 0)
  | _ => (0, 0)

/-- Character `χ_{e,m}` mod 16 as a Gaussian integer `(re, im)`:
`χ_{e,m}((-1)^eps 5^j) = (-1)^(e·eps) · i^(m·j)`. -/
def chi16 (e m a : Nat) : Int × Int :=
  let (eps, j) := dlog16 (a % 16)
  let base : Int × Int :=
    match (m * j) % 4 with
    | 0 => (1, 0)
    | 1 => (0, 1)
    | 2 => (-1, 0)
    | _ => (0, -1)
  if (e * eps) % 2 = 0 then base else (-base.1, -base.2)

/-- `Σ_χ conj(χ(a)) χ(b)` over all 8 characters mod 16, exact. -/
def orthSum (a b : Nat) : Int × Int :=
  let pairs : List (Nat × Nat) :=
    [0, 1].flatMap fun e => [0, 1, 2, 3].map fun m => (e, m)
  pairs.foldl
    (fun acc em =>
      let (ra, ia) := chi16 em.1 em.2 a
      let (rb, ib) := chi16 em.1 em.2 b
      (acc.1 + (ra * rb + ia * ib), acc.2 + (ra * ib - ia * rb)))
    (0, 0)

/-- Orthogonality mod 16: the sum is `8` if `a = b`, else `0`, for odd
residues. Hence `c_χ = conj(χ(a)) / 8` extracts the progression
`p ≡ a (mod 16)` from `ψ(x, χ)`, and no coefficient vanishes. -/
theorem orthogonality_mod16 :
    ∀ a ∈ [1, 3, 5, 7, 9, 11, 13, 15],
      ∀ b ∈ [1, 3, 5, 7, 9, 11, 13, 15],
        orthSum a b = if a = b then (8, 0) else (0, 0) := by decide

/-- Every character value at an odd residue is a unit: `|c_χ| = 1/8 ≠ 0`
for every `χ` and every odd class `a` mod 16. -/
theorem chi16_unit :
    ∀ e ∈ [0, 1], ∀ m ∈ [0, 1, 2, 3],
      ∀ a ∈ [1, 3, 5, 7, 9, 11, 13, 15],
        (chi16 e m a).1 ^ 2 + (chi16 e m a).2 ^ 2 = 1 := by decide

/-! ## Test 2: pressure equation, integer skeleton -/

theorem pressure_root_zero : 1 + 3 ^ 0 = 2 ^ (0 + 1) := by decide

theorem pressure_root_one : 1 + 3 ^ 1 = 2 ^ (1 + 1) := by decide

/-- Above `s = 1` the pressure expression is strictly positive at every
integer point; with the convexity argument in `README.md` the real
roots of `1 + 3^s = 2^(s+1)` are exactly `{0, 1}`. -/
theorem pressure_gt_of_two_le (s : Nat) (hs : 2 ≤ s) :
    2 ^ (s + 1) < 1 + 3 ^ s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : s = 0
    · subst h; omega
    · by_cases h1 : s = 1
      · subst h1; decide
      · have ih' := ih (by omega)
        have h3 : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide)
        rw [Nat.pow_succ 2 (s + 1), Nat.pow_succ 3 s]
        omega

/-! ## Test 3: Collatz `Π⁰₂` encoding -/

/-- Collatz, pinned: `∀ n ≥ 1, ∃ k, T^k n = 1`. `Π⁰₂` form. -/
def Collatz : Prop := ∀ n : Nat, 1 ≤ n → ∃ k : Nat, iter k n = 1

/-- The matrix of the `Π⁰₂` statement is decidable: failure of Collatz
is `Σ⁰₂` (`∃ n ∀ k, iter k n ≠ 1`), not a finite certificate. -/
instance matrix_decidable (k n : Nat) : Decidable (iter k n = 1) :=
  Nat.decEq _ _

/-- Stopping form: every `n ≥ 2` eventually drops below itself. -/
def Stopping : Prop := ∀ n : Nat, 2 ≤ n → ∃ k : Nat, iter k n < n

/-- The two `Π⁰₂` forms agree in the direction that costs induction:
stopping everywhere implies termination at `1`. -/
theorem stopping_imp_collatz : Stopping → Collatz := by
  intro hstop n
  refine Nat.strongRecOn n (fun n ih hn => ?_)
  by_cases h1 : n = 1
  · exact ⟨0, by rw [h1]; rfl⟩
  · obtain ⟨k, hk⟩ := hstop n (by omega)
    obtain ⟨j, hj⟩ := ih (iter k n) hk (iter_pos k hn)
    refine ⟨k + j, ?_⟩
    rw [iter_add]
    exact hj

end UpstairsPromotion

#print axioms UpstairsPromotion.affine_identity
#print axioms UpstairsPromotion.affine_fst
#print axioms UpstairsPromotion.parityVec_injective_mod16
#print axioms UpstairsPromotion.orthogonality_mod16
#print axioms UpstairsPromotion.chi16_unit
#print axioms UpstairsPromotion.pressure_gt_of_two_le
#print axioms UpstairsPromotion.stopping_imp_collatz

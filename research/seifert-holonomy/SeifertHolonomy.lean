/-!
# Seifert holonomy candidate, Lean-certified algebraic core

Candidate from PR #84: the checkerboard bend-parity sign (`B^2 = -I`,
bend count mod 4) versus the Seifert double-cover sign `λ ↦ -λ`
(central element `h = -1 ∈ I*`), with exceptional fibers `(2,3,5)`
giving fractional lifts.

Classical input (cited, NOT formalized here): the Poincaré sphere
`S^3 / I*` is Seifert fibered over `S^2(2,3,5)`, e.g. normalized
symbol `{-1; (o1,0); (2,1), (3,1), (5,1)}` (Euler number
`-1 + 1/2 + 1/3 + 1/5 = 1/30`), and `I*` has presentation
`⟨r,s,t | r^2 = s^3 = t^5 = rst⟩` with common value the central
element `h = -1`, `h^2 = 1`, `h ≠ 1`.

What this file proves, core-only Lean, from those relations as
hypotheses: each exceptional generator is a fractional root of the
sign (`r^2 = s^3 = t^5 = h`), doubling the exponent closes at `+1`,
flipping the lift sign (`x ↦ h*x`) destroys the relation for odd
exponents `3,5` but not for `2`, and the cyclic phase shadows
`Z/4, Z/6, Z/10` have the sign element at half the cycle.  The bend
is the `p = 2` case: one bend = phase `1 ∈ Z/4`, two bends = sign `2`.

What this file does NOT prove: the Seifert presentation itself, any
dictionary between Seifert loops and checkerboard paths, selection
of `α`, superposition, Born, or Bell.  Those stay open / candidate.
-/

/-- Iterated multiplication in a bare `Mul`/`One` type. -/
def pw {M : Type} [Mul M] [One M] (x : M) : Nat → M
  | 0 => 1
  | n + 1 => pw x n * x

section Abstract

variable {M : Type} [Mul M] [One M]

theorem pw_add (hAssoc : ∀ a b c : M, (a * b) * c = a * (b * c))
    (hMulOne : ∀ a : M, a * (1 : M) = a) (x : M) (m n : Nat) :
    pw x (m + n) = pw x m * pw x n := by
  induction n with
  | zero => simp [pw, hMulOne]
  | succ n ih =>
    rw [Nat.add_succ]
    show pw x (m + n) * x = pw x m * (pw x n * x)
    rw [ih, hAssoc]

theorem comm_pw (hAssoc : ∀ a b c : M, (a * b) * c = a * (b * c))
    (hOneMul : ∀ a : M, (1 : M) * a = a)
    (hMulOne : ∀ a : M, a * (1 : M) = a)
    {a b : M} (hcomm : a * b = b * a) (n : Nat) :
    a * pw b n = pw b n * a := by
  induction n with
  | zero => simp [pw, hOneMul, hMulOne]
  | succ n ih =>
    show a * (pw b n * b) = (pw b n * b) * a
    rw [← hAssoc, ih, hAssoc, hcomm, ← hAssoc]

/-- Powers of a product of commuting factors split.  This is the
    sign-flip mechanism: `(h*x)^p = h^p * x^p` for central `h`. -/
theorem pw_mul_comm (hAssoc : ∀ a b c : M, (a * b) * c = a * (b * c))
    (hOneMul : ∀ a : M, (1 : M) * a = a)
    (hMulOne : ∀ a : M, a * (1 : M) = a)
    {a b : M} (hcomm : a * b = b * a) (n : Nat) :
    pw (a * b) n = pw a n * pw b n := by
  induction n with
  | zero => simp [pw, hOneMul]
  | succ n ih =>
    show pw (a * b) n * (a * b) = (pw a n * a) * (pw b n * b)
    rw [ih, ← hAssoc (pw a n * pw b n) a b, hAssoc (pw a n) (pw b n) a,
      ← comm_pw hAssoc hOneMul hMulOne hcomm n,
      ← hAssoc (pw a n) a (pw b n), hAssoc (pw a n * a) (pw b n) b]

/-- The exact algebraic lemma.  Hypotheses are the classical
    Seifert/binary-icosahedral relations; conclusions are the
    fractional-lift sign statements. -/
theorem seifert_fractional_lifts
    (hAssoc : ∀ a b c : M, (a * b) * c = a * (b * c))
    (hOneMul : ∀ a : M, (1 : M) * a = a)
    (hMulOne : ∀ a : M, a * (1 : M) = a)
    (h r s t : M)
    (hh : pw h 2 = 1) (h_ne : h ≠ 1)
    (hr : pw r 2 = h) (hs : pw s 3 = h) (ht : pw t 5 = h)
    (hcomm_r : h * r = r * h) (hcomm_s : h * s = s * h)
    (hcomm_t : h * t = t * h)
    (s_ne_h : s ≠ h) (t_ne_h : t ≠ h) :
    -- doubling each exceptional exponent closes at +1, halfway is h ≠ 1
    pw r 4 = 1 ∧ pw r 2 ≠ 1 ∧
    pw s 6 = 1 ∧ pw s 3 ≠ 1 ∧ pw s 2 ≠ 1 ∧
    pw t 10 = 1 ∧ pw t 5 ≠ 1 ∧ pw t 2 ≠ 1 ∧
    -- flipping the lift sign: odd exponents lose the sign, p = 2 keeps it
    pw (h * s) 3 = 1 ∧ pw (h * t) 5 = 1 ∧ pw (h * r) 2 = h := by
  have hmul : h * h = 1 := by
    have e : pw h 2 = h * h := by simp [pw, hOneMul]
    rw [e] at hh
    exact hh
  have pw_h_3 : pw h 3 = h := by
    have e : pw h 3 = pw h 2 * pw h 1 := pw_add hAssoc hMulOne h 2 1
    rw [hh] at e
    simpa [pw, hOneMul] using e
  have pw_h_5 : pw h 5 = h := by
    have e : pw h 5 = pw h 2 * pw h 3 := pw_add hAssoc hMulOne h 2 3
    rw [hh, pw_h_3] at e
    simpa [hOneMul] using e
  have double_r : pw r 4 = 1 := by
    have e : pw r 4 = pw r 2 * pw r 2 := pw_add hAssoc hMulOne r 2 2
    rw [hr, hmul] at e
    exact e
  have double_s : pw s 6 = 1 := by
    have e : pw s 6 = pw s 3 * pw s 3 := pw_add hAssoc hMulOne s 3 3
    rw [hs, hmul] at e
    exact e
  have double_t : pw t 10 = 1 := by
    have e : pw t 10 = pw t 5 * pw t 5 := pw_add hAssoc hMulOne t 5 5
    rw [ht, hmul] at e
    exact e
  have s2_ne : pw s 2 ≠ 1 := by
    intro h2
    apply s_ne_h
    have e : pw s 3 = pw s 2 * pw s 1 := pw_add hAssoc hMulOne s 2 1
    rw [hs, h2] at e
    simpa [pw, hOneMul] using e.symm
  have t2_ne : pw t 2 ≠ 1 := by
    intro h2
    apply t_ne_h
    have h4 : pw t 4 = 1 := by
      have e : pw t 4 = pw t 2 * pw t 2 := pw_add hAssoc hMulOne t 2 2
      rw [h2, hOneMul] at e
      exact e
    have e : pw t 5 = pw t 4 * pw t 1 := pw_add hAssoc hMulOne t 4 1
    rw [ht, h4] at e
    simpa [pw, hOneMul] using e.symm
  have flip_s : pw (h * s) 3 = 1 := by
    rw [pw_mul_comm hAssoc hOneMul hMulOne hcomm_s 3, pw_h_3, hs]
    exact hmul
  have flip_t : pw (h * t) 5 = 1 := by
    rw [pw_mul_comm hAssoc hOneMul hMulOne hcomm_t 5, pw_h_5, ht]
    exact hmul
  have flip_r : pw (h * r) 2 = h := by
    rw [pw_mul_comm hAssoc hOneMul hMulOne hcomm_r 2, hh, hr, hOneMul]
  exact ⟨double_r, by rw [hr]; exact h_ne,
    double_s, by rw [hs]; exact h_ne, s2_ne,
    double_t, by rw [ht]; exact h_ne, t2_ne,
    flip_s, flip_t, flip_r⟩

end Abstract

/-! ## Cyclic phase shadows and the anyonic-α bookkeeping

Phase of `ζ_{2p} = exp(iπ/p)` as a fraction of a full turn is
`1/(2p)`: `1/4, 1/6, 1/10` for `p = 2, 3, 5`.  Read as
`exp(i·α·θ_p)` with loop angle `θ_p = 2π/p`, this is the *same*
`α = 1/2` for every `p` — the fraction comes from the angle, not
from a varying α.  Read per full winding, `α_eff = 1/(2p)`.
Fraction identities are checked at a common denominator in `Int`,
core-only. -/

/-- `k` steps of the generator of the phase cycle `Z/(2p)`. -/
def phaseStep (p k : Nat) : Nat := k % (2 * p)

/-- Sign element sits halfway around each exceptional phase cycle:
    `p` steps of `ζ_{2p}` give the sign, `2p` steps give `+1`, and
    no smaller positive number of steps gives `+1` (exact order
    `2p` in the cyclic shadow).  Bend comparison: in `Z/4`, one
    bend is step `1` (the `r` shadow) and two bends are step `2`,
    the sign — exactly PR #84's bend count mod 4. -/
theorem phase_orders :
    phaseStep 2 1 = 1 ∧ phaseStep 2 2 = 2 ∧ phaseStep 2 4 = 0 ∧
    phaseStep 3 3 = 3 ∧ phaseStep 3 6 = 0 ∧
    phaseStep 5 5 = 5 ∧ phaseStep 5 10 = 0 ∧
    (∀ k : Nat, k < 4 → k ≠ 0 → phaseStep 2 k ≠ 0) ∧
    (∀ k : Nat, k < 6 → k ≠ 0 → phaseStep 3 k ≠ 0) ∧
    (∀ k : Nat, k < 10 → k ≠ 0 → phaseStep 5 k ≠ 0) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> decide

/-- Sign-flipped generator in the phase shadow: multiplying by `-1`
    adds `p` steps.  Its `p`-th power is the sign for `p = 2` and
    `+1` for odd `p = 3, 5` — the Seifert relation selects the lift
    for odd exceptional fibers, and cannot distinguish lifts at
    `p = 2` (both square to the sign, as both bends do). -/
theorem phase_sign_flip :
    phaseStep 2 (2 * (1 + 2)) = 2 ∧
    phaseStep 3 (3 * (1 + 3)) = 0 ∧
    phaseStep 5 (5 * (1 + 5)) = 0 := by decide

/-- Euler number of the normalized Seifert symbol
    `{-1; (2,1), (3,1), (5,1)}`, at denominator 30:
    `-1 + 1/2 + 1/3 + 1/5 = 1/30`, i.e. `-30 + 15 + 10 + 6 = 1`.
    All `β_i = 1` are odd, which is exactly why
    `q_i^{a_i} = h^{-β_i} = h` (since `h^2 = 1`): odd `β` hits the
    sign sheet, even `β` would close at `+1`. -/
theorem euler_number : (-30 : Int) + 15 + 10 + 6 = 1 := by decide

/-- `β` parity is the whole sign question: `h^{-β}` in the sign
    cycle `Z/2` is the sign iff `β` is odd. -/
theorem beta_parity :
    (1 % 2 : Nat) = 1 ∧ (3 % 2 : Nat) = 1 ∧ (5 % 2 : Nat) = 1 ∧
    (0 % 2 : Nat) = 0 ∧ (2 % 2 : Nat) = 0 ∧ (4 % 2 : Nat) = 0 := by decide

/-- Same `α = 1/2`, three angles: phase fraction `α·(1/p) = 1/(2p)`.
    The content is the denominator doubling `2p = 4, 6, 10` for
    `p = 2, 3, 5`; the fraction identities themselves are checked
    exactly in `replay.py` with `Fraction`. -/
theorem alpha_half_denominators :
    2 * 2 = 4 ∧ 2 * 3 = 6 ∧ 2 * 5 = 10 := by decide

/-- No global abelian phase: the three local phase fractions sum to
    `1/4 + 1/6 + 1/10 = 31/60 ≠ 1/2 (mod 1)`, at denominator 60:
    `15 + 10 + 6 = 31 ≠ 30`.  So the cyclic-subgroup characters
    cannot be the restrictions of one homomorphism `I* → U(1)`
    sending `rst = h` to `-1` with these generator phases — as they
    must not, since `I*` is perfect (computation: derived subgroup
    is all 120 elements).  Exceptional fractions are local shadows,
    not a global anyonic character. -/
theorem phase_sum_not_sign : (15 : Int) + 10 + 6 = 31 ∧ (31 : Int) ≠ 30 := by
  decide

#print axioms seifert_fractional_lifts
#print axioms phase_orders
#print axioms phase_sign_flip
#print axioms phase_sum_not_sign

/-!
# Holonomy test, Lean-certified core

Sven, Dec 11 2026 20:41 CST: a quarter-turn followed by its inverse
gives +1; two checkerboard bends give i² = -1.  Identifying bends with
inverse turns therefore fails.  The checkerboard remembers bend count
mod 4: a lift of the direction-flip Z/2 to Z/4, the spinor sheet.

Core-only Lean (no Mathlib): Gaussian integers as pairs, 2×2 matrices
over them, and an explicit four-phase state.  Everything is proved by
computation / case analysis; `#print axioms` at the end.
-/

/-- Gaussian integer `re + im·i`. -/
structure G where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace G

def zero : G := ⟨0, 0⟩
def one : G := ⟨1, 0⟩
/-- The imaginary unit. -/
def i : G := ⟨0, 1⟩

def add (a b : G) : G := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : G) : G := ⟨-a.re, -a.im⟩
def mul (a b : G) : G := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

instance : Add G := ⟨add⟩
instance : Neg G := ⟨neg⟩
instance : Mul G := ⟨mul⟩
instance : Zero G := ⟨zero⟩
instance : One G := ⟨one⟩

/-- i² = -1, the stripped two-bend weight. -/
theorem i_sq : i * i = -1 := rfl

end G

/-- 2×2 matrix over the Gaussian integers, row-major. -/
structure Mat2 where
  a00 : G
  a01 : G
  a10 : G
  a11 : G
deriving DecidableEq, Repr

namespace Mat2

def mul (M N : Mat2) : Mat2 :=
  ⟨M.a00 * N.a00 + M.a01 * N.a10,
   M.a00 * N.a01 + M.a01 * N.a11,
   M.a10 * N.a00 + M.a11 * N.a10,
   M.a10 * N.a01 + M.a11 * N.a11⟩

def neg (M : Mat2) : Mat2 := ⟨-M.a00, -M.a01, -M.a10, -M.a11⟩

instance : Mul Mat2 := ⟨mul⟩
instance : Neg Mat2 := ⟨neg⟩

/-- Identity matrix. -/
def I : Mat2 := ⟨1, 0, 0, 1⟩

/-- Quarter-turn in a plane: `J = [[0,-1],[1,0]]`. -/
def J : Mat2 := ⟨0, -1, 1, 0⟩

/-- Checkerboard bend, magnitude stripped: `B = i·σₓ = [[0,i],[i,0]]`. -/
def B : Mat2 := ⟨0, G.i, G.i, 0⟩

/-- Powers by iterated multiplication. -/
def pow : Mat2 → Nat → Mat2
  | _, 0 => I
  | M, n + 1 => M * pow M n

/-- A quarter-turn followed by its inverse cancels: `J · J⁻¹ = +I`,
    where `J⁻¹ = -J`. -/
theorem J_mul_neg_J : J * (-J) = I := rfl

/-- `J² = -I` (what made the identification tempting). -/
theorem J_sq : J * J = -I := rfl

/-- Two bends do not cancel: `B² = -I`. -/
theorem B_sq : B * B = -I := rfl

/-- `B⁻¹ = -B`, and `-B ≠ B`: the bend is not its own inverse, and
    carries no orientation sign distinguishing bend₁ from bend₂. -/
theorem B_mul_neg_B : B * (-B) = I := rfl

theorem neg_B_ne_B : -B ≠ B := by decide

theorem J_ne_neg_J : J ≠ -J := by decide

/-- The naive identification is impossible: there is no assignment of
    the (identical) bends to a turn and its inverse, because that would
    force `B * B = J * (-J)`, i.e. `-I = I`. -/
theorem neg_I_ne_I : (-I : Mat2) ≠ I := by decide

theorem bend_pair_ne_turn_inverse_pair : B * B ≠ J * (-J) := by
  rw [B_sq, J_mul_neg_J]
  exact neg_I_ne_I

/-- Order of `B` is exactly 4: `B¹, B², B³ ≠ I` and `B⁴ = I`. -/
theorem B_pow_one_ne : pow B 1 ≠ I := by decide
theorem B_pow_two_ne : pow B 2 ≠ I := by decide
theorem B_pow_three_ne : pow B 3 ≠ I := by decide
theorem B_pow_four : pow B 4 = I := rfl

end Mat2

/-- Bend-count phase: the remembered state beyond direction. -/
inductive Phase
  | p0 | p1 | p2 | p3
deriving DecidableEq, Repr

namespace Phase

/-- One bend advances the phase by one (weight `i` per bend). -/
def next : Phase → Phase
  | .p0 => .p1
  | .p1 => .p2
  | .p2 => .p3
  | .p3 => .p0

/-- Amplitude `i^p` carried by the phase. -/
def amp : Phase → G
  | .p0 => 1
  | .p1 => G.i
  | .p2 => -1
  | .p3 => -G.i

/-- Each bend multiplies amplitude by `i`. -/
theorem amp_next (p : Phase) : amp (next p) = G.i * amp p := by
  cases p <;> rfl

/-- Two bends negate the amplitude: the spinor sign. -/
theorem amp_next_next (p : Phase) : amp (next (next p)) = -amp p := by
  cases p <;> rfl

/-- Four bends restore the phase exactly. -/
theorem next_four (p : Phase) : next (next (next (next p))) = p := by
  cases p <;> rfl

/-- Two bends do not restore the phase. -/
theorem next_next_ne (p : Phase) : next (next p) ≠ p := by
  cases p <;> decide

end Phase

/-- Full checkerboard state: direction (Z/2) × phase (Z/4). -/
structure State where
  dir : Bool
  phase : Phase
deriving DecidableEq, Repr

namespace State

/-- One bend: flip direction, advance phase. -/
def bend (s : State) : State := ⟨!s.dir, Phase.next s.phase⟩

/-- Projection to direction forgets the sheet: this is the Z/4 → Z/2
    lift.  Two bends restore direction but not state. -/
theorem bend_bend_dir (s : State) : (bend (bend s)).dir = s.dir := by
  cases s with
  | mk d p => cases d <;> rfl

theorem bend_bend_ne (s : State) : bend (bend s) ≠ s := by
  intro h
  have hphase := congrArg State.phase h
  simp only [bend] at hphase
  exact Phase.next_next_ne s.phase hphase

/-- Two bends negate amplitude while restoring direction:
    `(+ , 0)` and `(+, 2)` differ only by the remembered sign. -/
theorem bend_bend_amp (s : State) :
    Phase.amp (bend (bend s)).phase = -Phase.amp s.phase :=
  Phase.amp_next_next s.phase

/-- Four bends restore the full state: the lift has order 4. -/
theorem bend_four (s : State) : bend (bend (bend (bend s))) = s := by
  cases s with
  | mk d p =>
    show (⟨!(!(!(!d))), Phase.next (Phase.next (Phase.next (Phase.next p)))⟩ : State)
        = ⟨d, p⟩
    rw [Phase.next_four]
    cases d <;> rfl

/-- The reachable orbit from `(+, 0)` has four distinct states. -/
theorem orbit_four_distinct :
    bend ⟨true, .p0⟩ ≠ ⟨true, .p0⟩ ∧
    bend (bend ⟨true, .p0⟩) ≠ ⟨true, .p0⟩ ∧
    bend (bend (bend ⟨true, .p0⟩)) ≠ ⟨true, .p0⟩ ∧
    bend (bend (bend (bend ⟨true, .p0⟩))) = ⟨true, .p0⟩ := by
  decide

end State

#print axioms Mat2.bend_pair_ne_turn_inverse_pair
#print axioms Mat2.B_pow_four
#print axioms State.bend_bend_ne
#print axioms State.bend_four

set_option autoImplicit false
set_option warningAsError true

/-!
# BridgeScore — math as music, geometry as semantics

A note is a located charge: pitch is location in log-space, duration is
budget, velocity is charge.  A score is a proof obligation made audible:
intervals are differences (geometry), canon is clone, inversion is
reflection, retrograde is time reversal, cadence is strict descent.
Clone inherits the plan (intervals), never the status (absolute pitch /
paid-ness must be re-earned at the new location).
-/

namespace BridgeScore

/-- A note: pitch = location, dur = budget, vel = charge. -/
structure Note where
  pitch : Int
  dur : Nat
  vel : Nat
deriving DecidableEq, Repr

abbrev Score := List Note

/-- Interval between two notes: pure geometry, location-free. -/
def interval (a b : Note) : Int := b.pitch - a.pitch

/-- Transposition = bridge to a new location. -/
def transpose (k : Int) (s : Score) : Score :=
  s.map fun n => { n with pitch := n.pitch + k }

/-- Inversion about an axis = reflection. -/
def invert (axis : Int) (s : Score) : Score :=
  s.map fun n => { n with pitch := 2 * axis - n.pitch }

/-- Retrograde = read the proof backwards. -/
def retrograde (s : Score) : Score := s.reverse

/-- Canon/clone: same plan, new location, delayed entry. -/
def canon (k : Int) (s : Score) : Score := s ++ transpose k s

theorem transpose_interval (k : Int) (a b : Note) :
    interval { a with pitch := a.pitch + k } { b with pitch := b.pitch + k }
      = interval a b := by
  simp [interval]; omega

theorem transpose_length (k : Int) (s : Score) :
    (transpose k s).length = s.length := by simp [transpose]

theorem transpose_zero (s : Score) : transpose 0 s = s := by
  simp [transpose]

theorem transpose_add (k l : Int) (s : Score) :
    transpose l (transpose k s) = transpose (k + l) s := by
  induction s with
  | nil => rfl
  | cons n s ih =>
    simp [transpose] at ih ⊢
    constructor
    · cases n; simp; omega
    · exact ih

/-- Reflection is an involution: reflect twice, back home. -/
theorem invert_invert (axis : Int) (s : Score) :
    invert axis (invert axis s) = s := by
  induction s with
  | nil => rfl
  | cons n s ih =>
    simp [invert] at ih ⊢
    constructor
    · cases n; simp; omega
    · exact ih

theorem retrograde_retrograde (s : Score) :
    retrograde (retrograde s) = s := by simp [retrograde]

/-- Clone inherits the plan: canon doubles length, intervals preserved
    in the cloned voice by `transpose_interval`. -/
theorem canon_length (k : Int) (s : Score) :
    (canon k s).length = 2 * s.length := by
  simp [canon, transpose_length]; omega

/-- Excess of a note at price `t`: dissonance = charge above budget. -/
def excess (t : Nat) (n : Note) : Nat := n.vel - t * n.dur

/-- Spine: charge ≤ price·budget + excess.  Zero excess = consonant. -/
theorem charge_le (t : Nat) (n : Note) :
    n.vel ≤ t * n.dur + excess t n := by
  simp [excess]; omega

theorem excess_zero_iff (t : Nat) (n : Note) :
    excess t n = 0 ↔ n.vel ≤ t * n.dur := by
  simp [excess]; omega

/-- Location matters: same charge/budget multisets, different pairing
    of charge to budget, different total dissonance. -/
def totalExcess (t : Nat) (s : Score) : Nat :=
  (s.map (excess t)).sum

example : totalExcess 1 [{ pitch := 0, dur := 1, vel := 10 },
                          { pitch := 7, dur := 10, vel := 1 }] = 9 := by
  decide

example : totalExcess 1 [{ pitch := 0, dur := 10, vel := 10 },
                          { pitch := 7, dur := 1, vel := 1 }] = 0 := by
  decide

/-- Cadence = strict descent.  A cadence chain cannot cycle:
    equality is unpaid, exactly as in paid-path Collatz. -/
theorem cadence_no_cycle {a b : Nat} (h1 : a < b) (h2 : b < a) : False := by
  omega

theorem cadence_trans {a b c : Nat} (h1 : a < b) (h2 : b < c) : a < c := by
  omega

/-- Falsifier control: non-strict "cadence" cycles freely. -/
example : ∃ a b : Nat, a ≤ b ∧ b ≤ a ∧ a = b := ⟨5, 5, by omega, by omega, rfl⟩

/-- Boundary control: unison interval is zero; octave is 12. -/
example (n : Note) : interval n n = 0 := by simp [interval]
example : interval { pitch := 60, dur := 1, vel := 1 }
                   { pitch := 72, dur := 1, vel := 1 } = 12 := by decide

#print axioms transpose_interval
#print axioms invert_invert
#print axioms canon_length
#print axioms charge_le
#print axioms excess_zero_iff

end BridgeScore

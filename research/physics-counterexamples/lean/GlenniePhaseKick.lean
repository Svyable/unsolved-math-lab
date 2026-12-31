module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace GlenniePhaseKick

/-- A unit-modulus coherent phase preserves the magnitude of an off-diagonal entry. -/
theorem phase_preserves_coherence_square (c s x y : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc
    _ = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) := by ring
    _ = _ := by rw [h, one_mul]

/-- In a score linear in the single modified filter, the odd component isolates the phase error. -/
theorem phase_reversal (α β c s : ℝ) :
    (α * (1 - c) + β * s) - (α * (1 - c) + β * (-s)) = 2 * β * s := by
  ring

/-- Phase-sensitive readout of a maximally coherent state, with a quarter-turn analyzer. -/
theorem quadrature_readout (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (c ^ 2 + (s - 1) ^ 2) / 4 = (1 - s) / 2 := by
  nlinarith only [h]

/-- Exact score at a rational unit phase close to the identity. -/
theorem small_phase_score :
    (11584 / 531441 : ℚ) * (1 - 9999 / 10001) +
      (20608 / 531441 : ℚ) * (200 / 10001) = 4144768 / 5314941441 := by
  norm_num

#print axioms phase_preserves_coherence_square
#print axioms phase_reversal
#print axioms quadrature_readout
#print axioms small_phase_score

end GlenniePhaseKick

import K3bMatching

/-!
# Rigidity at the sharp two-color matching bound

This proves an exact equality criterion for the matching-polynomial numerator,
not merely an inequality. For three rows and b ≥ 3 columns, when
b - 2 < 2*d, attaining the universal numerator bound is equivalent to
having no monochromatic matching of size three.

It also constructs non-row-constant extremizers and a boundary falsifier.
The separate cylinder-refinement and CRT transports for Erdős #278 are not
assumed or claimed.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos278K3b

/-- The minimal pair count occurs exactly when the triple count vanishes. -/
theorem pairs_at_baseline_iff_no_triples (b : Nat) (hb : 3 ≤ b)
    (f g h : Nat → Bool) :
    monoPairs b f g h = b * (b - 1) ↔ monoTriples b f g h = 0 := by
  constructor
  · intro hp
    have hi := matching_identity b f g h
    rw [hp] at hi
    have he : (b - 2) * (b * (b - 1)) =
        (b - 2) * (b * (b - 1)) + 2 * monoTriples b f g h := by
      simpa only [Nat.mul_comm (b * (b - 1)) (b - 2)] using hi
    omega
  · intro ht
    have hi : (b - 2) * monoPairs b f g h =
        (b - 2) * (b * (b - 1)) := by
      calc
        _ = b * (b - 1) * (b - 2) + 2 * monoTriples b f g h :=
          matching_identity b f g h
        _ = (b - 2) * (b * (b - 1)) := by simp [ht, Nat.mul_comm]
    have hc : 0 < b - 2 := by omega
    have hu : monoPairs b f g h ≤ b * (b - 1) :=
      Nat.le_of_mul_le_mul_left (by omega) hc
    exact Nat.le_antisymm hu (monoPairs_lower b hb f g h)

/-- At a strictly positive coefficient, the sharp numerator bound
is attained exactly by colorings with no monochromatic triple. -/
theorem numerator_eq_bound_iff_no_triples
    (b d : Nat) (hb : 3 ≤ b) (hstrict : b - 2 < 2 * d)
    (f g h : Nat → Bool) :
    uniformNumerator b d f g h =
      ((3 * b * d * d : Nat) : Int) -
        ((b * (b - 1) * d : Nat) : Int) ↔
      monoTriples b f g h = 0 := by
  constructor
  · intro hn
    have he : d * monoPairs b f g h =
        b * (b - 1) * d + monoTriples b f g h := by
      unfold uniformNumerator at hn
      omega
    have ha := congrArg (fun x : Nat => d * x) (matching_identity b f g h)
    have hb' := congrArg (fun x : Nat => (b - 2) * x) he
    rw [Nat.mul_add] at ha hb'
    have hc :
        d * ((b - 2) * monoPairs b f g h) =
        (b - 2) * (d * monoPairs b f g h) := by ac_rfl
    have hd' :
        d * (b * (b - 1) * (b - 2)) =
        (b - 2) * (b * (b - 1) * d) := by ac_rfl
    have htwo :
        d * (2 * monoTriples b f g h) =
        (2 * d) * monoTriples b f g h := by ac_rfl
    rw [hc, hd', htwo] at ha
    have heq :
        (2 * d) * monoTriples b f g h =
        (b - 2) * monoTriples b f g h := by omega
    by_cases hzero : monoTriples b f g h = 0
    · exact hzero
    · have hp : 0 < monoTriples b f g h := by omega
      have hlt :
          (b - 2) * monoTriples b f g h <
          (2 * d) * monoTriples b f g h :=
        Nat.mul_lt_mul_of_pos_right hstrict hp
      omega
  · intro ht
    have hp := (pairs_at_baseline_iff_no_triples b hb f g h).2 ht
    simp [uniformNumerator, hp, ht, Nat.mul_comm]

/-- A single exceptional column in the middle row. -/
def pinnedMiddle (j : Nat) : Bool := j == 0

/-- This family has no monochromatic three-edge matching for any b. -/
theorem pinnedMiddle_no_triples (b : Nat) :
    monoTriples b (fun _ => true) pinnedMiddle (fun _ => false) = 0 := by
  have hz : (fun i j k : Nat =>
      if (true : Bool) = pinnedMiddle j ∧ pinnedMiddle j = false
        then (1 : Nat) else 0) = (fun _ _ _ => (0 : Nat)) := by
    funext i j k
    cases hh : pinnedMiddle j <;> simp
  unfold monoTriples
  rw [hz]
  simp [tripleSum, finiteSum_zero]

/-- The middle row genuinely varies across the first two columns. -/
theorem pinnedMiddle_not_constant : pinnedMiddle 0 ≠ pinnedMiddle 1 := by
  decide

/-- An infinite, non-row-constant family attaining the sharp bound. -/
theorem pinnedMiddle_attains_bound (b d : Nat)
    (hb : 3 ≤ b) (hstrict : b - 2 < 2 * d) :
    uniformNumerator b d (fun _ => true) pinnedMiddle (fun _ => false) =
      ((3 * b * d * d : Nat) : Int) -
        ((b * (b - 1) * d : Nat) : Int) :=
  (numerator_eq_bound_iff_no_triples b d hb hstrict
      (fun _ => true) pinnedMiddle (fun _ => false)).2
    (pinnedMiddle_no_triples b)

/-- Strictness cannot be replaced by a weak inequality: at b=4,d=1,
an all-one-color assignment has triples but nevertheless ties the bound. -/
theorem strictness_boundary_falsifier :
    uniformNumerator 4 1 (fun _ => false) (fun _ => false) (fun _ => false) =
        ((3 * 4 * 1 * 1 : Nat) : Int) -
          ((4 * (4 - 1) * 1 : Nat) : Int) ∧
    monoTriples 4 (fun _ => false) (fun _ => false) (fun _ => false) ≠ 0 := by
  decide

#print axioms pairs_at_baseline_iff_no_triples
#print axioms numerator_eq_bound_iff_no_triples
#print axioms pinnedMiddle_no_triples
#print axioms pinnedMiddle_not_constant
#print axioms pinnedMiddle_attains_bound
#print axioms strictness_boundary_falsifier

end Erdos278K3b

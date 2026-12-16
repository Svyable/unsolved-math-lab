import TwoLayer

set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos278TwoLayer

/-- At least b(b−1) monochromatic two-edge matchings are forced when b≥3. -/
theorem monoPairs_lower (b : Nat) (hb : 3 ≤ b) (f g h : Nat → Bool) :
    b * (b-1) ≤ monoPairs b f g h := by
  have hid := matching_identity b f g h
  apply Nat.le_of_mul_le_mul_left (c := b-2) ?_ (by omega)
  rw [Nat.mul_comm (b-2) (b*(b-1))]
  omega

/-- Pair intersections dominate weighted triple intersections. The sign
    condition k(b−2)≤2D is explicit; the matching identity is proved upstream. -/
theorem weighted_pair_cost_lower (b D k : Nat) (hb : 3 ≤ b)
    (hD : k*(b-2) ≤ 2*D) (f g h : Nat → Bool) :
    b*(b-1)*D + k*monoTriples b f g h ≤ monoPairs b f g h * D := by
  have hid := congrArg (fun z : Nat => z*D) (matching_identity b f g h)
  have hm := Nat.mul_le_mul_right (monoTriples b f g h) hD
  have hscaled : (b-2) * (monoPairs b f g h * D) =
      (b-2) * (b*(b-1)*D) + (2*D)*monoTriples b f g h := by
    calc
      _ = ((b-2)*monoPairs b f g h)*D := by simp [Nat.mul_assoc]
      _ = (b*(b-1)*(b-2) + 2*monoTriples b f g h)*D := hid
      _ = _ := by simp only [Nat.add_mul]; ac_rfl
  have hleft : (k*(b-2))*monoTriples b f g h =
      (b-2)*(k*monoTriples b f g h) := by ac_rfl
  rw [hleft] at hm
  apply Nat.le_of_mul_le_mul_left (c := b-2) ?_ (by omega)
  rw [Nat.mul_add]
  omega

/-- The first row has one color and the other two rows the other color.
    This coloring has no monochromatic matching of size three. -/
theorem row_split_no_triples (b : Nat) :
    monoTriples b (fun _ => false) (fun _ => true) (fun _ => true) = 0 := by
  simp [monoTriples, sum3, tripleBit]

/-- The row split attains the lower pair count for every b≥3. -/
theorem row_split_pair_count (b : Nat) (hb : 3 ≤ b) :
    monoPairs b (fun _ => false) (fun _ => true) (fun _ => true) = b*(b-1) := by
  have hi := matching_identity b (fun _ => false) (fun _ => true) (fun _ => true)
  rw [row_split_no_triples] at hi
  simp only [Nat.mul_zero, Nat.add_zero] at hi
  rw [Nat.mul_comm (b*(b-1)) (b-2)] at hi
  exact Nat.eq_of_mul_eq_mul_left (by omega) hi

/-- D³ times the union-measure correction in the proper uniform-cylinder
    interpretation. Under the theorem's hypotheses the subtraction is exact. -/
def matchingCost (b D : Nat) (f g h : Nat → Bool) : Nat :=
  monoPairs b f g h * D - monoTriples b f g h

/-- Exact minimum for the actual binary coloring counts, with an explicit
    attaining coloring. No combinatorial counting identity is an input. -/
theorem matching_cost_exact_minimum (b D : Nat) (hb : 3 ≤ b) (hD : b-2 ≤ 2*D) :
    (∀ f g h : Nat → Bool, b*(b-1)*D ≤ matchingCost b D f g h) ∧
      matchingCost b D (fun _ => false) (fun _ => true) (fun _ => true) = b*(b-1)*D := by
  constructor
  · intro f g h
    have hc := weighted_pair_cost_lower b D 1 hb (by omega) f g h
    unfold matchingCost
    omega
  · unfold matchingCost
    rw [row_split_pair_count b hb, row_split_no_triples]
    simp

/-- The matching polynomial at q=1/D, after multiplying by D³.
    Signed integer arithmetic retains the usual polynomial semantics. -/
def matchingNumerator (b D : Nat) (f g h : Nat → Bool) : Int :=
  Int.ofNat (3*b*D*D) - Int.ofNat (monoPairs b f g h * D) +
    Int.ofNat (monoTriples b f g h)

/-- Exact scaled matching-polynomial maximum over all actual colorings.
    Division, cylinder refinement, and CRT transport are separate steps. -/
theorem matching_polynomial_exact_maximum (b D : Nat) (hb : 3 ≤ b)
    (hD : b-2 ≤ 2*D) :
    (∀ f g h : Nat → Bool,
      matchingNumerator b D f g h ≤ Int.ofNat (3*b*D*D) - Int.ofNat (b*(b-1)*D)) ∧
      matchingNumerator b D (fun _ => false) (fun _ => true) (fun _ => true) =
        Int.ofNat (3*b*D*D) - Int.ofNat (b*(b-1)*D) := by
  constructor
  · intro f g h
    have hc := weighted_pair_cost_lower b D 1 hb (by omega) f g h
    unfold matchingNumerator
    omega
  · unfold matchingNumerator
    rw [row_split_pair_count b hb, row_split_no_triples]
    simp

/-- Each column has a different color. At b=2 the claimed positive
    correction would be false, even with D=6. -/
theorem two_columns_cost_falsifier :
    matchingCost 2 6 (fun j => j == 1) (fun j => j == 1) (fun j => j == 1) = 0 ∧
      2*(2-1)*6 = 12 := by decide

/-- D(b−2)≥2 is not the correct coefficient sign. With all edges the same
    color, b=5 and D=1 satisfy it but violate the alleged minimum. -/
theorem reversed_sign_falsifier :
    2 ≤ 1*(5-2) ∧
      matchingCost 5 1 (fun _ => true) (fun _ => true) (fun _ => true) = 0 ∧
      5*(5-1)*1 = 20 := by decide

end Erdos278TwoLayer

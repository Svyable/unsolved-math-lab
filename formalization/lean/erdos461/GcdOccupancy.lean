import Occupancy

namespace Erdos461

/-- A concrete finite model: distinct gcd values on a positive integer window. -/
def gcdWindowCount (n t Q : Nat) : Nat :=
  distinctCount (windowValues n t (fun m => Nat.gcd m Q))

/-- Every gcd divides its input, so its large values are automatically distinct
inside the length-t window. No smooth-factor or coprimality assumptions are needed. -/
theorem gcdWindowCount_eq_occupancy (n t Q : Nat) :
    gcdWindowCount n t Q =
      occupancy t (windowValues n t (fun m => Nat.gcd m Q)) := by
  exact window_distinctCount_eq_occupancy n t (fun m => Nat.gcd m Q)
    (by intro m _; exact Nat.gcd_dvd_left m Q)

/-- The concrete gcd model is periodic in the endpoint, for all n, t, and Q. -/
theorem gcdWindowCount_periodic (n t Q : Nat) :
    gcdWindowCount (n + Q) t Q = gcdWindowCount n t Q := by
  exact window_distinctCount_periodic_of_cap n t Q
    (fun m => Nat.gcd m Q) (fun m => Nat.gcd m Q)
    (by intro m _; exact Nat.gcd_dvd_left m Q)
    (by intros; rfl) (by intros; rfl)
    (by intro m; exact Nat.gcd_add_self_left Q m)

/-- Exact passage from divisor-valued components to distinct gcd values.
Both sides pass through occupancy; the desired cardinality equality is a conclusion. -/
theorem distinctCount_window_eq_gcdWindowCount (n t Q : Nat) (s : Nat → Nat)
    (hdiv : ∀ m, 0 < m → s m ∣ m)
    (hsmall : ∀ m, 0 < m → s m < t → Nat.gcd m Q = s m)
    (hlarge : ∀ m, 0 < m → (t ≤ Nat.gcd m Q ↔ t ≤ s m)) :
    distinctCount (windowValues n t s) = gcdWindowCount n t Q := by
  rw [gcdWindowCount_eq_occupancy]
  exact window_distinctCount_eq_capped_occupancy n t s (fun m => Nat.gcd m Q)
    hdiv hsmall hlarge

/-- Certified small-value and threshold agreement with gcd supplies a concrete
period for the original distinct-component count. -/
theorem distinctCount_window_periodic_from_gcd (n t Q : Nat) (s : Nat → Nat)
    (hdiv : ∀ m, 0 < m → s m ∣ m)
    (hsmall : ∀ m, 0 < m → s m < t → Nat.gcd m Q = s m)
    (hlarge : ∀ m, 0 < m → (t ≤ Nat.gcd m Q ↔ t ≤ s m)) :
    distinctCount (windowValues (n + Q) t s) = distinctCount (windowValues n t s) := by
  rw [distinctCount_window_eq_gcdWindowCount (n + Q) t Q s hdiv hsmall hlarge,
    distinctCount_window_eq_gcdWindowCount n t Q s hdiv hsmall hlarge,
    gcdWindowCount_periodic]

example : windowValues 5 4 (fun m => Nat.gcd m 36) = [6, 1, 4, 9] := by decide
example : gcdWindowCount 5 4 36 = 4 := by decide
example : gcdWindowCount 41 4 36 = 4 := by decide
example : gcdWindowCount 0 0 0 = 0 := by decide

/-- Inadequate prime-power caps can lose distinctions: 6 misses the power 4. -/
example : gcdWindowCount 0 4 6 = 3 ∧ gcdWindowCount 0 4 36 = 4 := by decide

#print axioms gcdWindowCount_eq_occupancy
#print axioms gcdWindowCount_periodic
#print axioms distinctCount_window_eq_gcdWindowCount
#print axioms distinctCount_window_periodic_from_gcd

end Erdos461

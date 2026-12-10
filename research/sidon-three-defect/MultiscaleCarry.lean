import Lean
namespace SidonCarryMulti

/-- One ordered pair cannot pay both adjacent carry ledgers. -/
theorem carry_has_at_most_one_side (p u l r : Int)
    (hl : -p < l ∧ l < p) (hr : -p < r ∧ r < p) :
    ¬ (l = u+p ∧ r = u-p) := by omega

/-- Aggregate count-to-deletions implication, independent of the witnesses'
enumeration or eventual normalization. -/
theorem deletion_floor (K N M : Nat) (bound : M ≤ (2*(K+1))*N)
    (positive : 0 < 2*(K+1)) : (M + (2*(K+1)-1))/(2*(K+1)) ≤ N := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul positive]
  change M + (2*(K+1)-1) < (N+1)*(2*(K+1))
  rw [Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_comm N]
  omega

#print axioms carry_has_at_most_one_side
#print axioms deletion_floor
end SidonCarryMulti

import Lean
set_option warningAsError true

namespace SidonOwnership

/-- Scalar consequence of the two ownership estimates. The finite
combinatorial derivation of the hypotheses is separate. -/
theorem escape_bound (n l r K e d : Nat)
    (hbal : n*n = 4*(l*r) + d*d)
    (hshell : K*K ≤ 2*e + d*d)
    (hmatch : l*r ≤ e + 9*(n*K)) :
    n*n ≤ 2738*e + 1369*(d*d) := by
  by_cases h : n ≤ 37*K
  · have hsq : n*n ≤ (37*K)*(37*K) :=
      Nat.le_trans (Nat.mul_le_mul_right n h) (Nat.mul_le_mul_left (37*K) h)
    have heq : (37*K)*(37*K) = 1369*(K*K) := by
      calc
        (37*K)*(37*K) = (37*37)*(K*K) := by ac_rfl
        _ = 1369*(K*K) := rfl
    rw [heq] at hsq
    omega
  · have hk : 37*K ≤ n := by omega
    have hnk : 37*(n*K) ≤ n*n := by
      calc
        37*(n*K) = n*(37*K) := by ac_rfl
        _ ≤ n*n := Nat.mul_le_mul_left n hk
    omega

#print axioms escape_bound
end SidonOwnership

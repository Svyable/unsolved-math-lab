import ChargeBudget

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Upper.Weights

/-- Truncated 1+v2(n), defined also at zero without partial recursion. -/
def delayWeight : Nat → Nat → Nat
  | 0, _ => 1
  | r+1, n => if n%2=0 then 1+delayWeight r (n/2) else 1

theorem delayWeight_pos (r n : Nat) : 1≤delayWeight r n := by
  cases r with
  | zero => decide
  | succ r =>
    unfold delayWeight
    split <;> omega

/-- Every actual alignment delay of length d consumes one of the
first d+1 charge slots of the truncated weight. -/
theorem divisor_weight (d r n v : Nat) (hr : d≤r) (he : n=2^d*v) :
    d+1≤delayWeight r n := by
  induction d generalizing r n with
  | zero => exact delayWeight_pos r n
  | succ d ih =>
    cases r with
    | zero => omega
    | succ r =>
      have htwo : n=2*(2^d*v) := by
        rw [he, Nat.pow_succ]
        ac_rfl
      have hm : n%2=0 := by omega
      have hh : n/2=2^d*v := by omega
      have hi := ih r (n/2) (by omega) hh
      simp only [delayWeight,if_pos hm]
      omega

/-- Sum over positive grid indices 1,...,N. The extra linear term bW
lets the even-index recursion shift b by two. -/
def weightSum (r b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => weightSum r b n +
      delayWeight r (n+1)*delayWeight r (n+1)+b*delayWeight r (n+1)

theorem weightSum_zero (b n : Nat) :
    weightSum 0 b n=(b+1)*n := by
  induction n with
  | zero => simp [weightSum]
  | succ n ih =>
    simp only [weightSum,delayWeight,Nat.mul_one,ih,Nat.mul_succ]
    omega

theorem weightSum_step (r b n : Nat) :
    weightSum (r+1) b n=(b+1)*n+weightSum r (b+2) (n/2) := by
  induction n with
  | zero => simp [weightSum]
  | succ n ih =>
    by_cases h : (n+1)%2=0
    · have hd : (n+1)/2=n/2+1 := by omega
      simp only [weightSum,delayWeight,if_pos h,ih,hd,Nat.mul_succ]
      have he : (1+delayWeight r (n/2+1))*(1+delayWeight r (n/2+1))+
          b*(1+delayWeight r (n/2+1)) =
          b+1+(delayWeight r (n/2+1)*delayWeight r (n/2+1)+
            (b+2)*delayWeight r (n/2+1)) := by grind only
      grind only
    · have hd : (n+1)/2=n/2 := by omega
      simp only [weightSum,delayWeight,if_neg h,Nat.mul_one,ih,hd,Nat.mul_succ]
      omega

/-- Exact finite layer-count identity: no use of a p-adic valuation library
or an infinite series. -/
theorem weightSum_eq_budget (r b n : Nat) :
    weightSum r b n=Erdos845Upper.dyadicBudget r n (b+1) := by
  induction r generalizing b n with
  | zero =>
    exact weightSum_zero b n
  | succ r ih =>
    rw [weightSum_step,ih]
    change (b+1)*n+Erdos845Upper.dyadicBudget r (n/2) (b+2+1) =
      (b+1)*n+Erdos845Upper.dyadicBudget r (n/2) (b+1+2)
    have he : b+2+1=b+1+2 := by omega
    rw [he]

/-- Uniform squared weight budget for the actual truncated per-index charges. -/
theorem actual_weight_budget (r n : Nat) : weightSum r 0 n≤6*n := by
  rw [weightSum_eq_budget]
  exact Erdos845Upper.dyadic_budget_six r n

theorem weights_fixture :
    delayWeight 4 8=4 ∧ delayWeight 2 8=3 ∧ weightSum 4 0 8=37 := by decide

#print axioms divisor_weight
#print axioms weightSum_step
#print axioms weightSum_eq_budget
#print axioms actual_weight_budget
#print axioms weights_fixture

end Erdos845Upper.Weights

import Lean

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Carry

def forwardStep (m b n : Nat) : Nat := m*((n+b)/2)

def backwardStep (m b h : Nat) : Nat :=
  if h = 0 then 0 else 2*((h-1)/m+1)-b

/-- Exact inverse threshold, valid even at zero and on both rounding branches. -/
theorem step_dual (m b n h : Nat) (hm : 0 < m) :
    h ≤ forwardStep m b n ↔ backwardStep m b h ≤ n := by
  by_cases hz : h = 0
  · subst h
    simp [forwardStep, backwardStep]
  · simp only [forwardStep, backwardStep, if_neg hz]
    calc
      h ≤ m*((n+b)/2) ↔ h-1 < ((n+b)/2)*m := by
        rw [Nat.mul_comm m ((n+b)/2)]
        omega
      _ ↔ (h-1)/m < (n+b)/2 := (Nat.div_lt_iff_lt_mul hm).symm
      _ ↔ (h-1)/m+1 ≤ (n+b)/2 := by omega
      _ ↔ ((h-1)/m+1)*2 ≤ n+b := Nat.le_div_iff_mul_le (by decide)
      _ ↔ 2*((h-1)/m+1)-b ≤ n := by omega

def forwardPath : List (Nat × Nat) → Nat → Nat
  | [], n => n
  | (m,b)::es, n => forwardPath es (forwardStep m b n)

def backwardPath : List (Nat × Nat) → Nat → Nat
  | [], h => h
  | (m,b)::es, h => backwardStep m b (backwardPath es h)

/-- Forward survival can be evaluated by a single backward threshold for the same bits. -/
theorem path_dual (es : List (Nat × Nat)) (n h : Nat)
    (hv : ∀ e ∈ es, 0 < e.1) :
    h ≤ forwardPath es n ↔ backwardPath es h ≤ n := by
  induction es generalizing n with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨m,b⟩ := e
    have hm : 0 < m := hv (m,b) (by simp)
    have ht : ∀ e ∈ es, 0 < e.1 := fun e he => hv e (by simp [he])
    change h ≤ forwardPath es (forwardStep m b n) ↔
      backwardStep m b (backwardPath es h) ≤ n
    exact (ih (forwardStep m b n) ht).trans
      (step_dual m b n (backwardPath es h) hm)

theorem survival_dual (es : List (Nat × Nat)) (n : Nat)
    (hv : ∀ e ∈ es, 0 < e.1) :
    0 < forwardPath es n ↔ backwardPath es 1 ≤ n :=
  path_dual es n 1 hv

/-- The two uniform-bit outcomes conserve the normalized first moment. -/
theorem step_mean (m n : Nat) :
    forwardStep m 0 n + forwardStep m 1 n = m*n := by
  have h : (n+0)/2+(n+1)/2 = n := by omega
  unfold forwardStep
  rw [← Nat.mul_add, h]

/-- Even carries are inactive independently of the digit choice. -/
theorem step_inactive (m k b : Nat) (hb : b ≤ 1) :
    forwardStep m b (2*k) = m*k := by
  unfold forwardStep
  have h : (2*k+b)/2 = k := by omega
  rw [h]

/-- At odd carries the two alternatives differ by exactly one scaled unit. -/
theorem step_active (m k : Nat) :
    forwardStep m 1 (2*k+1) = forwardStep m 0 (2*k+1)+m := by
  unfold forwardStep
  have h0 : (2*k+1+0)/2 = k := by omega
  have h1 : (2*k+1+1)/2 = k+1 := by omega
  rw [h0,h1,Nat.mul_add,Nat.mul_one]

/-- Arbitrarily long deterministic inactive stretches in the abstract carry model.
This is not a claim about reachability from the actual smooth-number initial carry. -/
theorem long_inactive (r k : Nat) :
    forwardPath (List.replicate r (1,0)) (2^r*k) = k ∧
    forwardPath (List.replicate r (1,1)) (2^r*k) = k := by
  induction r with
  | zero => simp [forwardPath]
  | succ r ih =>
    have he : 2^(r+1)*k = 2*(2^r*k) := by
      rw [Nat.pow_succ, Nat.mul_comm (2^r) 2, Nat.mul_assoc]
    simp only [List.replicate_succ, forwardPath, he]
    rw [step_inactive 1 (2^r*k) 0 (by decide),
        step_inactive 1 (2^r*k) 1 (by decide), Nat.one_mul]
    exact ih

theorem threshold_fixture :
    forwardPath [(3,1),(1,0),(3,0)] 3 = 3 ∧
    backwardPath [(3,1),(1,0),(3,0)] 3 = 3 := by decide

#print axioms step_dual
#print axioms path_dual
#print axioms survival_dual
#print axioms step_mean
#print axioms step_inactive
#print axioms step_active
#print axioms long_inactive
#print axioms threshold_fixture

end Erdos845Carry

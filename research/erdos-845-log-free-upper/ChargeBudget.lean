import Lean
set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Upper

/-- The truncated weighted divisibility budget. At a=1 this is
sum_{j=0}^r (2j+1) floor(N/2^j). -/
def dyadicBudget : Nat → Nat → Nat → Nat
  | 0, n, a => a*n
  | r+1, n, a => a*n + dyadicBudget r (n/2) (a+2)

theorem dyadicBudget_le (r n a : Nat) :
    dyadicBudget r n a ≤ (2*a+4)*n := by
  induction r generalizing n a with
  | zero =>
    exact Nat.mul_le_mul_right n (by omega)
  | succ r ih =>
    have hr := ih (n/2) (a+2)
    have hh : (n/2)*2 ≤ n := by omega
    have hm := Nat.mul_le_mul_left (a+4) hh
    have he : (2*(a+2)+4)*(n/2) = (a+4)*((n/2)*2) := by
      grind only
    rw [he] at hr
    have ht := Nat.le_trans hr hm
    have hs : a*n+(a+4)*n = (2*a+4)*n := by grind only
    simp only [dyadicBudget]
    rw [← hs]
    omega

/-- Uniform squared-delay budget (independent of the truncation depth). -/
theorem dyadic_budget_six (r n : Nat) : dyadicBudget r n 1 ≤ 6*n := by
  exact dyadicBudget_le r n 1

/-- A boundary aligned r time steps in the past has a current index divisible by 2^r. -/
theorem odd_multiplier_delay (r n m k : Nat) (hm : m%2 = 1)
    (he : n*m = 2^r*k) : ∃ v : Nat, n = 2^r*v := by
  induction r generalizing n k with
  | zero => exact ⟨n, by simp⟩
  | succ r ih =>
    have hmod := congrArg (fun z : Nat => z%2) he
    have hn : n%2 = 0 := by
      simpa [Nat.pow_succ, Nat.mul_mod, hm] using hmod
    have hn2 : n = 2*(n/2) := by omega
    have he' : 2*((n/2)*m) = 2*(2^r*k) := by
      calc
        _ = n*m := by rw [← Nat.mul_assoc, ← hn2]
        _ = 2^(r+1)*k := he
        _ = _ := by rw [Nat.pow_succ, Nat.mul_comm (2^r) 2, Nat.mul_assoc]
    have hc := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he'
    obtain ⟨v,hv⟩ := ih (n/2) k hc
    refine ⟨v, ?_⟩
    calc
      n = 2*(n/2) := hn2
      _ = 2*(2^r*v) := by rw [hv]
      _ = 2^(r+1)*v := by rw [Nat.pow_succ, Nat.mul_comm (2^r) 2, Nat.mul_assoc]

/-- Positive current indices cannot persist for arbitrarily long on bounded grids. -/
theorem delay_deadline (r n m k N : Nat) (hm : m%2 = 1)
    (he : n*m = 2^r*k) (hn : 0 < n) (hN : n ≤ N) : 2^r ≤ N := by
  obtain ⟨v,hv⟩ := odd_multiplier_delay r n m k hm he
  have hvp : 1 ≤ v := by
    by_cases hz : v = 0
    · simp [hz] at hv
      omega
    · omega
  have hh := Nat.mul_le_mul_left (2^r) hvp
  rw [Nat.mul_one, ← hv] at hh
  exact Nat.le_trans hh hN

def normA : List (Int × Int) → Int
  | [] => 0
  | (a,_)::xs => a*a + normA xs

def normB : List (Int × Int) → Int
  | [] => 0
  | (_,b)::xs => b*b + normB xs

def dot : List (Int × Int) → Int
  | [] => 0
  | (a,b)::xs => a*b + dot xs

theorem square_nonneg (z : Int) : 0 ≤ z*z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem cross_nonneg (a b : Int) (xs : List (Int × Int)) :
    0 ≤ a*a*normB xs + b*b*normA xs - 2*a*b*dot xs := by
  induction xs with
  | nil => simp [normA, normB, dot]
  | cons x xs ih =>
    obtain ⟨u,v⟩ := x
    have hsq := square_nonneg (a*v-b*u)
    have he : a*a*normB ((u,v)::xs) + b*b*normA ((u,v)::xs) -
        2*a*b*dot ((u,v)::xs) =
        (a*a*normB xs + b*b*normA xs - 2*a*b*dot xs) +
        (a*v-b*u)*(a*v-b*u) := by
      simp only [normA, normB, dot]
      grind only
    rw [he]
    omega

/-- Exact finite weighted Cauchy-Schwarz, with no division or real analysis. -/
theorem weighted_cauchy (xs : List (Int × Int)) :
    dot xs*dot xs ≤ normA xs*normB xs := by
  induction xs with
  | nil => simp [normA, normB, dot]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    have hc := cross_nonneg a b xs
    have he : normA ((a,b)::xs)*normB ((a,b)::xs) -
        dot ((a,b)::xs)*dot ((a,b)::xs) =
        (normA xs*normB xs-dot xs*dot xs) +
        (a*a*normB xs+b*b*normA xs-2*a*b*dot xs) := by
      simp only [normA, normB, dot]
      grind only
    omega

/-- The sum of the individual charges is paid by the energy and squared delay budgets. -/
theorem charge_budget (xs : List (Int × Int)) (A W E : Int)
    (hA : 0 ≤ A) (hD : A ≤ dot xs)
    (hW : normA xs ≤ W) (hE : normB xs ≤ E)
    (hB : 0 ≤ normB xs) (hW0 : 0 ≤ W) :
    A*A ≤ W*E := by
  have ha := Int.mul_self_le_mul_self hA hD
  have hb := weighted_cauchy xs
  have hc := Int.mul_le_mul_of_nonneg_right hW hB
  have hd := Int.mul_le_mul_of_nonneg_left hE hW0
  exact Int.le_trans ha (Int.le_trans hb (Int.le_trans hc hd))

theorem budget_fixture : dyadicBudget 3 8 1 = 37 ∧
    dyadicBudget 4 8 1 = 37 := by decide

/-- Dropping the multiplier oddness destroys the divisibility implication. -/
theorem even_multiplier_falsifier :
    (1:Nat)*8=2^3*1 ∧ ¬ (∃ v : Nat, 1=2^3*v) := by
  constructor
  · decide
  · rintro ⟨v,hv⟩
    omega

#print axioms dyadicBudget_le
#print axioms dyadic_budget_six
#print axioms odd_multiplier_delay
#print axioms delay_deadline
#print axioms weighted_cauchy
#print axioms charge_budget
#print axioms budget_fixture
#print axioms even_multiplier_falsifier
end Erdos845Upper

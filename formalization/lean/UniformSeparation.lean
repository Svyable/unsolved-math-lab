import Lean.Elab.Tactic.Omega

/-! Exact algebraic and arithmetic bridge for the uniform separation proof.
This file does NOT formalize CFSG, character theory, Haar measure or the theorem
on probabilistic square weight. The group identities are stated for an abstract
associative multiplication, so do not require mathlib. -/
namespace UniformSeparation

theorem commute_mul {G : Type} (mul : G → G → G)
    (assoc : ∀ x y z : G, mul (mul x y) z = mul x (mul y z))
    (t x y : G) (hx : mul t x = mul x t) (hy : mul t y = mul y t) :
    mul t (mul x y) = mul (mul x y) t := by
  calc
    mul t (mul x y) = mul (mul t x) y := (assoc t x y).symm
    _ = mul (mul x t) y := by rw [hx]
    _ = mul x (mul t y) := assoc x t y
    _ = mul x (mul y t) := by rw [hy]
    _ = mul (mul x y) t := (assoc x y t).symm

theorem centralizes_generator {G : Type} (mul : G → G → G)
    (assoc : ∀ x y z : G, mul (mul x y) z = mul x (mul y z))
    (one t a g : G) (right_one : ∀ x : G, mul x one = x)
    (htt : mul t t = one)
    (hgt : mul g t = mul t g)
    (hgat : mul g (mul a t) = mul (mul a t) g) :
    mul g a = mul a g := by
  have hc : mul (mul g a) t = mul (mul a g) t := by
    calc
      mul (mul g a) t = mul g (mul a t) := assoc g a t
      _ = mul (mul a t) g := hgat
      _ = mul a (mul t g) := assoc a t g
      _ = mul a (mul g t) := by rw [hgt]
      _ = mul (mul a g) t := (assoc a g t).symm
  calc
    mul g a = mul (mul (mul g a) t) t := by rw [assoc, htt, right_one]
    _ = mul (mul (mul a g) t) t := by rw [hc]
    _ = mul a g := by rw [assoc, htt, right_one]

/-- If the distinguished generators have trivial common centralizer, then
the probes t and a_i*t have trivial common centralizer as well. -/
theorem probe_centralizer {G I : Type} (mul : G → G → G)
    (assoc : ∀ x y z : G, mul (mul x y) z = mul x (mul y z))
    (one t : G) (right_one : ∀ x : G, mul x one = x)
    (htt : mul t t = one) (a : I → G)
    (trivial : ∀ g : G, (∀ i : I, mul g (a i) = mul (a i) g) → g = one)
    (g : G) (hgt : mul g t = mul t g)
    (hgat : ∀ i : I, mul g (mul (a i) t) = mul (mul (a i) t) g) :
    g = one := by
  apply trivial g
  intro i
  exact centralizes_generator mul assoc one t (a i) g right_one htt hgt (hgat i)

/-- All probe products centralize t, not just pairs. -/
def prod {G : Type} (mul : G → G → G) (one : G) : List G → G
  | [] => one
  | x :: xs => mul x (prod mul one xs)

theorem commute_prod {G : Type} (mul : G → G → G)
    (assoc : ∀ x y z : G, mul (mul x y) z = mul x (mul y z))
    (one t : G) (left_one : ∀ x : G, mul one x = x)
    (right_one : ∀ x : G, mul x one = x)
    (xs : List G) (h : ∀ x ∈ xs, mul t x = mul x t) :
    mul t (prod mul one xs) = mul (prod mul one xs) t := by
  induction xs with
  | nil => simp [prod, left_one, right_one]
  | cons x xs ih =>
    have hx : mul t x = mul x t := h x (by simp)
    have htail : ∀ y ∈ xs, mul t y = mul y t := by
      intro y hy
      exact h y (by simp [hy])
    exact commute_mul mul assoc t x (prod mul one xs) hx (ih htail)

/-- Exponent bookkeeping: n-1 from the kernel count, at least n+5
from the survival probability, leaves a summable N^-6 majorant. -/
theorem kernel_tail_exponent (n loss : Int) (h : n+5 ≤ loss) :
    n-1-loss ≤ -6 := by
  omega

/-- The character-degree lower bound q^(r/3) turns N^-6 into q^-2r. -/
theorem rank_tail_exponent (r threeLogN : Int) (h : r ≤ threeLogN) :
    -6*threeLogN ≤ -6*r := by
  omega

/-- Three distinct odd prime factors have the strict fixed-point gap
needed for the alternating tail. -/
theorem alternating_gap (d f M : Nat) (hM : M = 2*d+f)
    (hbudget : 6*f ≤ 11*d) : M + 23*f ≤ 46*d := by
  omega

end UniformSeparation

#print axioms UniformSeparation.commute_mul
#print axioms UniformSeparation.centralizes_generator
#print axioms UniformSeparation.probe_centralizer
#print axioms UniformSeparation.commute_prod
#print axioms UniformSeparation.kernel_tail_exponent
#print axioms UniformSeparation.rank_tail_exponent
#print axioms UniformSeparation.alternating_gap
